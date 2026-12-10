import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages

/-! Slow full-velocity operators of an installed mixed stage. A covector
with values in the ambient Euclidean space changes chart by composing
its values with the actual chart transition and applying one Jacobian.
The old envelopes are evaluated at the new slow width before this
change of chart. -/

noncomputable section
open Set Filter Function Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

variable {n q : ℕ} {κ «ι» M : Type*} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Op" => X →L[ℝ] Y
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option quotPrecheck false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance prvtDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance prvtDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance prvtChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance prvtChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

/-- Derivatives of the source composition through N, one covariant
Jacobian through N+1, and the product rule at order N. -/
def returnedVelocityChartPrice (T : ℝ≥0) (N : ℕ) : ℝ≥0 :=
  2^N*(∑ k ∈ Finset.range (N+1), (k.factorial:ℝ≥0)*T^k)*T^(N+1)

/-- Quantitative pullback of a full slow velocity operator on a
singleton observation. The input uses the same radius in both charts. -/
theorem ForcingJet.velocity_pullback {N : ℕ} {v : Pos} (hv : (v:ℝ) ≤ 1) {U O Z : Set X} {z : X}
    (openU : IsOpen U) (openO : IsOpen O) (center : z ∈ U) (R : X → X)
    (reg : ContDiffOn ℝ ∞ R U) (maps : MapsTo R U O) (sample : R z ∈ Z)
    (T : ℝ≥0) (one : 1 ≤ T) (tr : ∀ k, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ (T:ℝ)^k)
    {f : X → Op} {C : ℝ} (src : ForcingJet N v O Z f C) :
    ForcingJet N v U {z} (fun x ↦ (f (R x)).comp (fderiv ℝ R x)) ((returnedVelocityChartPrice T N:ℝ)*C) := by
  let A := ∑ k ∈ Finset.range (N+1), (k.factorial:ℝ)*(T:ℝ)^k
  have a0 : 0 ≤ A := Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg T.2 _)
  have holds : ({z}:Set X) ⊆ U := Set.singleton_subset_iff.2 center
  have comp : ForcingJet N v U {z} (f ∘ R) (A*C) := by
    have smooth := src.smooth.comp reg maps
    refine ⟨smooth,smooth.of_le (by simp),mul_nonneg a0 src.budget.2.1,?_⟩
    intro k hk y hy
    have yz : y = z := Set.mem_singleton_iff.mp hy
    subst y
    let B := C/(v:ℝ)^k
    have pos := pow_pos v.property k
    have outer (p : ℕ) (hp : p ≤ k) : ‖iteratedFDerivWithin ℝ p f O (R z)‖ ≤ B := by
      rw [iteratedFDerivWithin_of_isOpen p openO (maps center)]
      apply (le_div_iff₀ pos).2
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one v.property.le hv hp) (norm_nonneg _)).trans
        (src.budget.2.2 p (hp.trans hk) _ sample)
    have bound := norm_iteratedFDerivWithin_comp_le src.smooth reg (n := k) (by simp) openO.uniqueDiffOn
      openU.uniqueDiffOn maps center (C := B) («D» := (T:ℝ)) outer (fun p h1 hp ↦ by
        rw [iteratedFDerivWithin_of_isOpen p openU center]; exact tr p h1 (by omega))
    have price : (k.factorial:ℝ)*(T:ℝ)^k ≤ A := Finset.single_le_sum
      (f := fun p : ℕ ↦ (p.factorial:ℝ)*(T:ℝ)^p) (fun p _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
    calc
      _ = (v:ℝ)^k*‖iteratedFDerivWithin ℝ k (f ∘ R) U z‖ := by rw [iteratedFDerivWithin_of_isOpen k openU center]
      _ ≤ (v:ℝ)^k*((k.factorial:ℝ)*B*(T:ℝ)^k) := mul_le_mul_of_nonneg_left bound pos.le
      _ = ((k.factorial:ℝ)*(T:ℝ)^k)*C := by dsimp only [B]; field_simp [pos.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right price src.budget.2.1
  have jac : ForcingJet N v U {z} (fderiv ℝ R) ((T:ℝ)^(N+1)) := by
    have smooth := ((contDiffOn_infty_iff_fderiv_of_isOpen openU).mp reg).2
    refine ⟨smooth,smooth.of_le (by simp),pow_nonneg T.2 _,?_⟩
    intro k hk y hy
    have yz : y = z := Set.mem_singleton_iff.mp hy
    subst y
    rw [norm_iteratedFDeriv_fderiv]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le hv)).trans
      ((tr _ (by omega) (by omega)).trans (pow_le_pow_right₀ (by exact_mod_cast one) (by omega)))
  have result := ForcingJet.bilinear openU holds (ContinuousLinearMap.compL ℝ X X Y)
    (ContinuousLinearMap.norm_compL_le ℝ X X Y) comp jac
  apply result.increase
  change (2:ℝ)^N*(A*C)*(T:ℝ)^(N+1) ≤ (returnedVelocityChartPrice T N:ℝ)*C
  dsimp only [returnedVelocityChartPrice,A]
  push_cast
  exact le_of_eq (by ring)

/-- The two real-linear velocity operators belong to the same global
material character. This transports the operators on all tangent
arguments at once, before differentiating them in the chart variables. -/
theorem MixedPhysicalWeight.material_operators_overlap (W : Weight) (site : Site) (phase : κ → M → ℝ)
    (wave : κ → ℝ) (b s : «ι») (a : Option (Fin W.weight.count)) (z : X)
    (hz : z ∈ (site.chart b).target) (inside : (site.chart b).symm z ∈ (site.chart s).source) :
    let L := site.withMaterialPhases phase wave
    let tab (i : «ι») := WeightCarrierTable.integer W.weight W.label (L.phase i) (L.wavelength i)
    let T := (L.chart s : M → X) ∘ ((L.chart b).symm : X → M)
    let read := fullIntegerVelocityOperators (tab b) (L.chart b) z a
    let native := fullIntegerVelocityOperators (tab s) (L.chart s) (T z) a
    read = (native.1.comp (fderiv ℝ T z),native.2.comp (fderiv ℝ T z)) := by
  intro L tab T read native
  have pair (u : X) : (read.1 u,read.2 u) = (native.1 (fderiv ℝ T z u),native.2 (fderiv ℝ T z u)) :=
    (fullIntegerVelocityOperators_apply (tab b) _ z u a).trans
      ((congrFun (W.realVelocity_chart_transition L b s z u hz inside
        (W.materialAgreement_of_pullback site phase wave hz inside)) a).trans
      (fullIntegerVelocityOperators_apply (tab s) _ _ _ a).symm)
  exact Prod.ext (ContinuousLinearMap.ext (fun u ↦ congrArg Prod.fst (pair u)))
    (ContinuousLinearMap.ext (fun u ↦ congrArg Prod.snd (pair u)))

/-- Transport the purchased native pair to one observer. The open
neighborhood is obtained from the source domain, not from the sampling
set, which may be closed and may have empty interior. -/
theorem returnedVelocity_at_observer (W : Weight) (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (s b : «ι») (a : Option (Fin W.weight.count)) (N : ℕ) (v : Pos) (hv : (v:ℝ) ≤ 1)
    (Ω Z : Set X) (openΩ : IsOpen Ω) (z : X) (hz : z ∈ (site.chart b).target)
    (hit : (site.chart b).symm z ∈ (site.chart s).source) (T : ℝ≥0) (one : 1 ≤ T) :
    let L := site.withMaterialPhases phase wave
    let R := (L.chart s : M → X) ∘ ((L.chart b).symm : X → M)
    let tab (k : «ι») := WeightCarrierTable.integer W.weight W.label (L.phase k) (L.wavelength k)
    R z ∈ Ω → R z ∈ Z →
    (∀ k, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ (T:ℝ)^k) →
    ∀ C, (ForcingJet N v Ω Z (fun y ↦ (fullIntegerVelocityOperators (tab s) (L.chart s) y a).1) C ∧
      ForcingJet N v Ω Z (fun y ↦ (fullIntegerVelocityOperators (tab s) (L.chart s) y a).2) C) →
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ForcingJet N v O {z} (fun y ↦ (fullIntegerVelocityOperators (tab b) (L.chart b) y a).1) ((returnedVelocityChartPrice T N:ℝ)*C) ∧
      ForcingJet N v O {z} (fun y ↦ (fullIntegerVelocityOperators (tab b) (L.chart b) y a).2) ((returnedVelocityChartPrice T N:ℝ)*C) := by
  intro L R tab hΩ sample tr C native
  let e := L.chart s
  let d := L.chart b
  let U := d.target ∩ (d.symm : X → M) ⁻¹' e.source
  have openU : IsOpen U := d.isOpen_inter_preimage_symm e.open_source
  have reg : ContDiffOn ℝ ∞ R U := maximalTransition_contDiffOn
    (nativeChart_mem_maximalAtlas (L.atlas.smoothChart s) _ _) (nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) _ _)
  let O := U ∩ R ⁻¹' Ω
  have oo : IsOpen O := reg.continuousOn.isOpen_inter_preimage openU openΩ
  have mem : z ∈ O := ⟨⟨hz,hit⟩,hΩ⟩
  have maps : MapsTo R O Ω := fun _ hy ↦ hy.2
  have regO := reg.mono (show O ⊆ U from Set.inter_subset_left)
  have first := native.1.velocity_pullback hv oo openΩ mem R regO maps sample T one tr
  have second := native.2.velocity_pullback hv oo openΩ mem R regO maps sample T one tr
  refine ⟨O,oo,mem,first.congr oo (Set.singleton_subset_iff.2 mem) ?_,second.congr oo (Set.singleton_subset_iff.2 mem) ?_⟩
  · intro y hy
    exact congrArg Prod.fst (W.material_operators_overlap site phase wave b s a y hy.1.1 hy.1.2)
  · intro y hy
    exact congrArg Prod.snd (W.material_operators_overlap site phase wave b s a y hy.1.1 hy.1.2)

section Margins
variable [Fintype «ι»]

/-- One unscaled transition bound for every native center and scale on
the fixed observation and carrier windows of the atlas. -/
def Smoothing.BufferedScalarAtlas.returnedVelocityTransition (A : BufferedScalarAtlas «ι» n M)
    (window : «ι» → Set M) (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (A.chart i).source)
    (N : ℕ) : ℝ≥0 :=
  ⟨A.integerPacketTransitionCost window closed inside N,
    zero_le_one.trans (A.integerPacketTransitionCost_spec window closed inside N).1⟩

/-- Prepay all three possible receiver orders before selecting the
material cells, their exponents, or their actual positions. -/
def returnedVelocityAtlasBudget (A : BufferedScalarAtlas «ι» n M)
    (window : «ι» → Set M) (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (A.chart i).source)
    (m d : ℕ) : ℝ≥0 :=
  ∑ k : Fin 3, let N := quarticFeedbackSourceOrder m d k
    returnedVelocityChartPrice (A.returnedVelocityTransition window closed inside N) N

theorem returnedVelocityAtlasBudget_covers (L : Site) (m d : ℕ) (k : Fin 3) :
    let N := quarticFeedbackSourceOrder m d k
    returnedVelocityChartPrice (L.atlas.returnedVelocityTransition L.window L.closed L.inside N) N ≤
      returnedVelocityAtlasBudget L.atlas L.window L.closed L.inside m d :=
  Finset.single_le_sum (f := fun l : Fin 3 ↦ returnedVelocityChartPrice (L.atlas.returnedVelocityTransition L.window L.closed L.inside (quarticFeedbackSourceOrder m d l)) (quarticFeedbackSourceOrder m d l)) (fun _ _ ↦ bot_le) (Finset.mem_univ k)

/-- Install a valid pair of chart tariffs in the stage rates before
electing the feedback parameters. Only the physical atlas windows and
the finite grades enter these constants. -/
def NativeGridSeedCosts.withReturnedAtlas (K : NativeGridSeedCosts) (A : BufferedScalarAtlas «ι» n M)
    (window : «ι» → Set M) (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (A.chart i).source)
    (m d : ℕ) : NativeGridSeedCosts :=
  {K with chart := fun _ ↦ returnedVelocityAtlasBudget A window closed inside m d}

end Margins

private theorem seedFees_pays {I : Type*} (active : Finset I) (seed fee : I → ℝ)
    {h δ τ : ℝ} {r : ℕ} (hh : 0 < h) (hd : 0 < δ) (incoming slot : ForcingSeedRate)
    (paid : incoming.Pays h δ τ r (∑ a ∈ active,seed a))
    (nonneg : ∀ a ∈ active, 0 ≤ fee a)
    (single : ∀ a ∈ active, fee a ≤ seed a*slot.value h δ τ 1) :
    (incoming.times slot).Pays h δ τ (r+1) (∑ a ∈ active,fee a) := by
  have unit : slot.Pays h δ τ 1 (slot.value h δ τ 1) :=
    ⟨slot.value_nonneg hh.le hd.le _ _,le_rfl⟩
  apply (paid.mul hh hd unit).down (Finset.sum_nonneg nonneg)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum single

private theorem seedMass_chart_slot (p s word : ForcingSeedRate) (degree : ℕ) (cut : ForcingSeedRate) (chart : ℝ≥0) :
    (ForcingSeedRate.fixed chart).times ((mixedActiveSeedRate degree p cut s).times word) =
      mixedActiveSeedRate degree p cut ((ForcingSeedRate.fixed chart).times (s.times word)) := by
  unfold ForcingSeedRate.fixed ForcingSeedRate.times mixedActiveSeedRate
  congr 1 <;> ring

section WeightReturns
variable [Fintype «ι»] [T2Space M]
variable (W : (MixedPhysicalWeight κ n M)) (site : (MixedPhysicalSite κ «ι» n M)) (phase : κ → M → ℝ) (wave : κ → ℝ)
local notation "Lᵣ" => site.withMaterialPhases phase wave
local notation "tabᵣ" => (fun b ↦ WeightCarrierTable.integer W.weight W.label ((Lᵣ).phase b) ((Lᵣ).wavelength b))

/-- Transport the slow native velocity of each actual output slot and sum
only the slots on the observer's occupied source bodies. This step uses the
same output for both quadratures and is independent of the inverse that made it. -/
theorem MixedPhysicalWeight.returned_velocity_mode_window
    (N : ℕ) (v : Pos) (hv : (v:ℝ) ≤ 1) (source : Fin W.weight.count → «ι»)
    (domain samples body : Fin W.weight.count → Set X)
    (geometry : ∀ a, IsOpen (domain a) ∧ body a ⊆ samples a ∧ samples a ⊆ domain a ∧
      domain a ⊆ ((Lᵣ).chart (source a)).target ∧ ((Lᵣ).chart (source a)).symm '' body a ⊆ (Lᵣ).window (source a))
    (support : ∀ a, tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆
      ((Lᵣ).chart (source a)).symm '' body a)
    (fee : Fin W.weight.count → ℝ)
    (native : ∀ a, let e := (Lᵣ).chart (source a)
      ForcingJet N v (domain a) (samples a) (fun x ↦ (fullIntegerVelocityOperators (tabᵣ (source a)) e x (some a)).1) (fee a) ∧
      ForcingJet N v (domain a) (samples a) (fun x ↦ (fullIntegerVelocityOperators (tabᵣ (source a)) e x (some a)).2) (fee a))
    (chart : ℝ≥0) (chartBudget : returnedVelocityChartPrice
      ((Lᵣ).atlas.returnedVelocityTransition (Lᵣ).window (Lᵣ).closed (Lᵣ).inside N) N ≤ chart)
    (modeRate : ForcingSeedRate) (τ : ℝ) (degree : ℕ) (b : «ι») (z : X) (hz : z ∈ (Lᵣ).obs b)
    (spend : modeRate.Pays (Lᵣ).amplitude (Lᵣ).δ τ degree
      (∑ a ∈ activeIntegerPacketModes (Lᵣ).chart source body b z,fee a)) :
    ∃ O : Set X, ∃ fees : Fin W.weight.count → ℝ, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lᵣ).chart b).target ∧
      (∀ a, ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).1) (fees a) ∧
        ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).2) (fees a)) ∧
      ((ForcingSeedRate.fixed chart).times modeRate).Pays (Lᵣ).amplitude (Lᵣ).δ τ degree (∑ a,fees a) := by
  classical
  let active := activeIntegerPacketModes (Lᵣ).chart source body b z
  let price := fun a ↦ (chart:ℝ)*fee a
  let list := fun a ↦ if a ∈ active then price a else 0
  have target : z ∈ ((Lᵣ).chart b).target := nativeOuterCutoff_support_in_chart ((Lᵣ).atlas.supportCutoff b) _ _ hz
  have off (a) (outside : a ∉ active) :
      ((Lᵣ).chart b).symm z ∉ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) :=
    fun hit ↦ outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,support a hit⟩)
  have observed (a) (ha : a ∈ active) :
      ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
        ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).1) (price a) ∧
        ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).2) (price a) := by
    let e := (Lᵣ).chart (source a)
    obtain ⟨opened,marked,inDomain,inChart,carried⟩ := geometry a
    obtain ⟨p,hp,same⟩ := (Finset.mem_filter.mp ha).2
    have inSamples := marked hp
    have atSource := inDomain inSamples
    have nativeTarget := inChart atSource
    have hit : ((Lᵣ).chart b).symm z ∈ e.source := same ▸ e.map_target nativeTarget
    have atP : e (((Lᵣ).chart b).symm z) = p := by rw [← same]; exact e.right_inv nativeTarget
    have transition := (Lᵣ).atlas.integerPacketTransitionCost_spec (Lᵣ).window (Lᵣ).closed (Lᵣ).inside N
    let A := (Lᵣ).atlas.returnedVelocityTransition (Lᵣ).window (Lᵣ).closed (Lᵣ).inside N
    obtain ⟨O,oo,here,r,j⟩ := returnedVelocity_at_observer W site phase wave (source a) b (some a)
      N v hv (domain a) (samples a) opened z target hit A (by exact_mod_cast transition.1)
      (by change e (((Lᵣ).chart b).symm z) ∈ domain a; rw [atP]; exact atSource)
      (by change e (((Lᵣ).chart b).symm z) ∈ samples a; rw [atP]; exact inSamples)
      (fun t ht htN ↦ transition.2 (Lᵣ).center (Lᵣ).scale (Lᵣ).smallScale _ _ z hz (carried ⟨p,hp,same⟩) t ht (by omega))
      (fee a) (native a)
    have bound : (returnedVelocityChartPrice A N:ℝ)*fee a ≤ price a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast chartBudget) (native a).1.budget.2.1
    exact ⟨O,oo,here,r.increase bound,j.increase bound⟩
  let modesOnly : QuarticWeight n M := {W.weight with mean := 0, meanSmooth := contMDiff_const}
  let T : WeightCarrierTable modesOnly := ⟨(tabᵣ b).phase,(tabᵣ b).unit⟩
  have zeroSlot := fullIntegerVelocityOperators_mean T ((Lᵣ).chart b)
    (nativeChart_mem_maximalAtlas ((Lᵣ).atlas.smoothChart b) _ _) N v ((Lᵣ).chart b).target {z}
    ((Lᵣ).chart b).open_target (Set.singleton_subset_iff.2 target) Subset.rfl 0 le_rfl (by
      intro k _ y _
      change (v:ℝ)^k*‖iteratedFDeriv ℝ (k+1) (fun _ : X ↦ (0:Y)) y‖ ≤ 0
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0:Y),Pi.zero_apply,norm_zero,mul_zero])
  obtain ⟨O,openO,hit,inside,paid⟩ := exists_singleton_fullVelocityJetTable T ((Lᵣ).chart b) z target
    N v ((Lᵣ).chart b).target ((Lᵣ).chart b).open_target target active price 0 off zeroSlot observed
  refine ⟨O,list,openO,hit,inside,fun a ↦ paid (some a),?_⟩
  have supported : (∑ a,list a) = ∑ a ∈ active,list a :=
    (Finset.sum_subset (Finset.subset_univ active) (fun a _ ha ↦ by simp [list,ha])).symm
  have total : (∑ a,list a) = (chart:ℝ)*(∑ a ∈ active,fee a) := by
    rw [supported,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a ha ↦ by simp [list,price,ha])
  exact ForcingSeedRate.Pays.chart (Lᵣ).positive (Real.rpow_pos_of_pos (Lᵣ).positive _) spend chart
    (by rw [total]; exact mul_nonneg chart.property spend.nonneg) total.le

/-- The original seed on each occupied cut and label pays its native
velocity fee at the receiving width. The chart multiplier and the bound
on the number of those pairs then pay all observed mode slots. -/
theorem MixedPhysicalWeight.returned_velocity_mode_window_of_occupied_seeds {Cut : Type*} [DecidableEq Cut]
    (N : ℕ) (v : Pos) (hv : (v:ℝ) ≤ 1) (source : Fin W.weight.count → «ι»)
    (domain samples body : Fin W.weight.count → Set X)
    (geometry : ∀ a, IsOpen (domain a) ∧ body a ⊆ samples a ∧ samples a ⊆ domain a ∧
      domain a ⊆ ((Lᵣ).chart (source a)).target ∧ ((Lᵣ).chart (source a)).symm '' body a ⊆ (Lᵣ).window (source a))
    (support : ∀ a, tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆
      ((Lᵣ).chart (source a)).symm '' body a)
    (fee : Fin W.weight.count → ℝ)
    (native : ∀ a, let e := (Lᵣ).chart (source a)
      ForcingJet N v (domain a) (samples a) (fun x ↦ (fullIntegerVelocityOperators (tabᵣ (source a)) e x (some a)).1) (fee a) ∧
      ForcingJet N v (domain a) (samples a) (fun x ↦ (fullIntegerVelocityOperators (tabᵣ (source a)) e x (some a)).2) (fee a))
    (chart : ℝ≥0) (chartBudget : returnedVelocityChartPrice
      ((Lᵣ).atlas.returnedVelocityTransition (Lᵣ).window (Lᵣ).closed (Lᵣ).inside N) N ≤ chart)
    (seed : Fin W.weight.count → ℝ) (cut : Fin W.weight.count → Cut) (P : Finset κ)
    (wordDegree r : ℕ) (primary cuts incoming slot : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (b : «ι») (z : X) (hz : z ∈ (Lᵣ).obs b)
    (many : primary.Pays (Lᵣ).amplitude (Lᵣ).δ τ 0 (P.card:ℝ)) :
    let active := activeIntegerPacketModes (Lᵣ).chart source body b z
    cuts.Pays (Lᵣ).amplitude (Lᵣ).δ τ 0 ((active.image cut).card:ℝ) →
    (∀ a ∈ active, W.label a ∈ integerPrimaryWords P wordDegree) →
    Set.InjOn (fun a ↦ (cut a,W.label a)) (active : Set (Fin W.weight.count)) →
    (∀ a ∈ active, incoming.Pays (Lᵣ).amplitude (Lᵣ).δ τ r (seed a)) →
    (∀ a ∈ active, fee a ≤ seed a*slot.value (Lᵣ).amplitude (Lᵣ).δ τ 1) →
    ∃ O : Set X, ∃ fees : Fin W.weight.count → ℝ, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lᵣ).chart b).target ∧
      (∀ a, ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).1) (fees a) ∧
        ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).2) (fees a)) ∧
      (mixedActiveSeedRate wordDegree primary cuts
        ((ForcingSeedRate.fixed chart).times (incoming.times slot))).Pays (Lᵣ).amplitude (Lᵣ).δ τ (r+1) (∑ a,fees a) := by
  classical
  intro active held inPool unique seedPaid single
  have dp : 0 < (Lᵣ).δ := Real.rpow_pos_of_pos (Lᵣ).positive _
  have seeds := forcingSeed_mixed_slot_mass active (active.image cut) cut W.label P wordDegree r seed
    (Lᵣ).positive (Lᵣ).small dp hτ primary cuts incoming many held
    (fun a ha ↦ Finset.mem_image_of_mem _ ha) inPool unique seedPaid
  have localFees := seedFees_pays active seed fee (Lᵣ).positive dp
    (mixedActiveSeedRate wordDegree primary cuts incoming) slot seeds
    (fun a _ ↦ (native a).1.budget.2.1) single
  obtain ⟨O,fees,opened,hit,inside,rows,paid⟩ :=
    W.returned_velocity_mode_window site phase wave N v hv source domain samples body geometry support
      fee native chart chartBudget _ τ (r+1) b z hz localFees
  rw [seedMass_chart_slot primary incoming slot wordDegree cuts chart] at paid
  exact ⟨O,fees,opened,hit,inside,rows,paid⟩

private theorem MixedPhysicalWeight.returned_velocity_slots_with_mean
    (N : ℕ) (v : Pos) (b : «ι») (z : X) (meanFee : ℝ) (nonneg : 0 ≤ meanFee)
    (meanJet : ∀ t ≤ N, (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1) (W.weight.mean ∘ (((Lᵣ).chart b).symm : X → M)) z‖ ≤ meanFee)
    (O : Set X) (f : Fin W.weight.count → ℝ) (opened : IsOpen O) (hit : z ∈ O) (target : O ⊆ ((Lᵣ).chart b).target)
    (rows : ∀ a, ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).1) (f a) ∧
      ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).2) (f a)) :
    FullVelocityJetTable (tabᵣ b) ((Lᵣ).chart b) N v O {z} (Option.elim' meanFee f) := by
  have mean := fullIntegerVelocityOperators_mean (tabᵣ b) ((Lᵣ).chart b)
    (nativeChart_mem_maximalAtlas ((Lᵣ).atlas.smoothChart b) _ _) N v O {z}
    opened (Set.singleton_subset_iff.2 hit) target meanFee nonneg
    (fun t ht w hw ↦ by rcases Set.mem_singleton_iff.mp hw with rfl; exact meanJet t ht)
  exact fullVelocityJetTable_of_slots (tabᵣ b) ((Lᵣ).chart b) N v O {z} meanFee f mean rows

/-- Adjoin the derivative budget of this very output's mean to the observed
slow modes. The mean and mode fees retain their separate amplitude exponents. -/
theorem MixedPhysicalWeight.returned_velocity_window_of_modes
    (N : ℕ) (v : Pos) (meanRate modeRate : ForcingSeedRate) {τ : ℝ} (hτ : 0 ≤ τ) (degree : ℕ)
    (b : «ι») (z : X) (meanFee : ℝ) (meanPaid : meanRate.Pays (Lᵣ).amplitude (Lᵣ).δ τ degree meanFee)
    (meanJet : ∀ t ≤ N, (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1) (W.weight.mean ∘ (((Lᵣ).chart b).symm : X → M)) z‖ ≤ meanFee)
    (O : Set X) (f : Fin W.weight.count → ℝ) (opened : IsOpen O) (hit : z ∈ O) (target : O ⊆ ((Lᵣ).chart b).target)
    (rows : ∀ a, ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).1) (f a) ∧
      ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).2) (f a))
    (pay : modeRate.Pays (Lᵣ).amplitude (Lᵣ).δ τ degree (∑ a,f a)) :
    ∃ fees : Option (Fin W.weight.count) → ℝ, FullVelocityJetTable (tabᵣ b) ((Lᵣ).chart b) N v O {z} fees ∧
      (meanRate.plus modeRate).Pays (Lᵣ).amplitude (Lᵣ).δ τ degree (∑ a,fees a) := by
  refine ⟨Option.elim' meanFee f,MixedPhysicalWeight.returned_velocity_slots_with_mean W site phase wave N v b z
    meanFee meanPaid.nonneg meanJet O f opened hit target rows,?_⟩
  have total := meanPaid.add (Lᵣ).positive (Lᵣ).small (Real.rpow_pos_of_pos (Lᵣ).positive _) hτ pay
  simpa only [Fintype.sum_option,Option.elim',add_comm] using total

section SelectedGridReturns

variable {Base : Type*} [Fintype Base] [DecidableEq Base]
variable (U V Z : (MixedPhysicalWeight κ n M)) (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U) (i : Fin 3)
variable (base : Base → OpenPartialHomeomorph M (E n)) (originalWindow : Base → Set M)
  (o : Base → (E n)) (spacing : Pos) (I : Finset (Base × (Fin n → ℤ)))
  («π» : SmoothPartitionOfUnity I 𝓘(ℝ,E n) M univ)
  (subordinate : «π».IsSubordinate (fun c ↦ nativeGridWindow (base c.val.1) (originalWindow c.val.1)
    (o c.val.1) spacing c.val.2))
  (origin : I → «ι») (window cell : I → Set (E n))
local notation "gridLabels" => (fun c : I ↦ selectedReturnWordSet
  (fourierCellPrimaryPalette Lᵣ U cover (origin c) (window c)) (i.val+2) (cell c)
  ((Lᵣ).forcing U V Z i (origin c)))
local notation "GridSlot" => Fin (Fintype.card (MixedGridEntries gridLabels))
local notation "gridCut" => mixedGridCell gridLabels
variable (countEq : W.weight.count = Fintype.card (MixedGridEntries (fun c : I ↦
  selectedReturnWordSet (fourierCellPrimaryPalette (site.withMaterialPhases phase wave) U cover (origin c) (window c))
    (i.val+2) (cell c) ((site.withMaterialPhases phase wave).forcing U V Z i (origin c)))))
local notation "gridSlot" => Fin.cast countEq
variable (source : Fin (Fintype.card (MixedGridEntries (fun c : I ↦
  selectedReturnWordSet (fourierCellPrimaryPalette (site.withMaterialPhases phase wave) U cover (origin c) (window c))
    (i.val+2) (cell c) ((site.withMaterialPhases phase wave).forcing U V Z i (origin c))))) → «ι»)
  (domain samples body : Fin (Fintype.card (MixedGridEntries (fun c : I ↦
    selectedReturnWordSet (fourierCellPrimaryPalette (site.withMaterialPhases phase wave) U cover (origin c) (window c))
      (i.val+2) (cell c) ((site.withMaterialPhases phase wave).forcing U V Z i (origin c))))) → Set (E n))
local notation "originalSlots" => activeIntegerPacketModes (Lᵣ).chart
  (fun a : Fin W.weight.count ↦ source (gridSlot a)) (fun a ↦ body (gridSlot a))
local notation "cutRate" => ForcingSeedRate.fixed ((Fintype.card Base : ℝ≥0)*2^n)

include subordinate in
/-- Return the selected grid modes of this very weight. Its label and the
support of each of its two fields identify its original partition cell.
The fixed material purchase pays the whole primary list. -/
theorem MixedPhysicalWeight.returned_velocity_mode_window_on_selected_grid
    (labels : ∀ a, W.label a = mixedGridLabel gridLabels (gridSlot a))
    (geometry : ∀ a, IsOpen (domain a) ∧ body a ⊆ samples a ∧ samples a ⊆ domain a ∧
      domain a ⊆ ((Lᵣ).chart (source a)).target ∧ ((Lᵣ).chart (source a)).symm '' body a ⊆ (Lᵣ).window (source a))
    (support : ∀ a, tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆
      ((Lᵣ).chart (source (gridSlot a))).symm '' body (gridSlot a))
    (onCell : ∀ a, tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆
      tsupport («π» (gridCut (gridSlot a))))
    (N : ℕ) (v : Pos) (hv : (v:ℝ) ≤ 1) (fee seed : Fin W.weight.count → ℝ)
    (native : ∀ a, let t := gridSlot a; let e := (Lᵣ).chart (source t)
      ForcingJet N v (domain t) (samples t) (fun x ↦ (fullIntegerVelocityOperators (tabᵣ (source t)) e x (some a)).1) (fee a) ∧
      ForcingJet N v (domain t) (samples t) (fun x ↦ (fullIntegerVelocityOperators (tabᵣ (source t)) e x (some a)).2) (fee a))
    (chart : ℝ≥0) (chartBudget : returnedVelocityChartPrice
      ((Lᵣ).atlas.returnedVelocityTransition (Lᵣ).window (Lᵣ).closed (Lᵣ).inside N) N ≤ chart)
    (r : ℕ) (primary incoming slot : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (b : «ι») (z : X) (hz : z ∈ (Lᵣ).obs b)
    (globalCount : primary.Pays (Lᵣ).amplitude (Lᵣ).δ τ 0 (U.weight.count:ℝ))
    (seedPaid : ∀ a ∈ originalSlots b z, incoming.Pays (Lᵣ).amplitude (Lᵣ).δ τ r (seed a))
    (single : ∀ a ∈ originalSlots b z, fee a ≤ seed a*slot.value (Lᵣ).amplitude (Lᵣ).δ τ 1) :
    ∃ O : Set X, ∃ fees : Fin W.weight.count → ℝ, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lᵣ).chart b).target ∧
      (∀ a, ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).1) (fees a) ∧
        ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).2) (fees a)) ∧
      (mixedActiveSeedRate (i.val+2) primary cutRate
        ((ForcingSeedRate.fixed chart).times (incoming.times slot))).Pays (Lᵣ).amplitude (Lᵣ).δ τ (r+1) (∑ a,fees a) := by
  classical
  let marked := fun t : GridSlot ↦ body t ∩ ((Lᵣ).chart (source t)).symm ⁻¹' tsupport («π» (gridCut t))
  have inCell (t : GridSlot) : ((Lᵣ).chart (source t)).symm '' marked t ⊆ tsupport («π» (gridCut t)) := by
    rintro _ ⟨p,hp,rfl⟩
    exact hp.2
  obtain ⟨marks,cutCount,ancestry,unique⟩ := selectedGrid_occupied_seed_geometry
    Lᵣ U V Z cover i base originalWindow o spacing I «π» subordinate origin window cell source marked inCell b z
  let active := activeIntegerPacketModes (Lᵣ).chart (fun a : Fin W.weight.count ↦ source (gridSlot a))
    (fun a ↦ marked (gridSlot a)) b z
  let gridActive := activeIntegerPacketModes (Lᵣ).chart source marked b z
  have earlier (a) (ha : a ∈ active) : a ∈ originalSlots b z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Set.image_mono (show marked (gridSlot a) ⊆ body (gridSlot a)
      from Set.inter_subset_left)) (Finset.mem_filter.mp ha).2⟩
  have cuts : active.image (fun a ↦ gridCut (gridSlot a)) ⊆ gridActive.image gridCut := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image.mpr ⟨gridSlot a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩,rfl⟩
  have cutBound : ((active.image (fun a ↦ gridCut (gridSlot a))).card:ℝ) ≤ (Fintype.card Base:ℝ)*2^n :=
    (show ((active.image (fun a ↦ gridCut (gridSlot a))).card:ℝ) ≤ ((gridActive.image gridCut).card:ℝ)
      by exact_mod_cast Finset.card_le_card cuts).trans cutCount
  have localGeometry (a : Fin W.weight.count) :
      IsOpen (domain (gridSlot a)) ∧ marked (gridSlot a) ⊆ samples (gridSlot a) ∧
      samples (gridSlot a) ⊆ domain (gridSlot a) ∧
      domain (gridSlot a) ⊆ ((Lᵣ).chart (source (gridSlot a))).target ∧
      ((Lᵣ).chart (source (gridSlot a))).symm '' marked (gridSlot a) ⊆ (Lᵣ).window (source (gridSlot a)) := by
    obtain ⟨op,bs,sd,dc,inWindow⟩ := geometry (gridSlot a)
    have sub : marked (gridSlot a) ⊆ body (gridSlot a) := Set.inter_subset_left
    exact ⟨op,sub.trans bs,sd,dc,(Set.image_mono sub).trans inWindow⟩
  have localSupport (a : Fin W.weight.count) :
      tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆
        ((Lᵣ).chart (source (gridSlot a))).symm '' marked (gridSlot a) := by
    intro y hy
    obtain ⟨p,hp,eq⟩ := support a hy
    exact ⟨p,⟨hp, by have h := onCell a hy; rw [← eq] at h; exact h⟩,eq⟩
  apply W.returned_velocity_mode_window_of_occupied_seeds site phase wave N v hv
    (fun a ↦ source (gridSlot a)) (fun a ↦ domain (gridSlot a)) (fun a ↦ samples (gridSlot a))
    (fun a ↦ marked (gridSlot a)) localGeometry localSupport fee native chart chartBudget seed (fun a ↦ gridCut (gridSlot a))
    (Finset.univ.image cover.primary) (i.val+2) r primary cutRate incoming slot τ hτ b z hz
    (globalCount.down (by positivity) marks)
  · exact ForcingSeedRate.fixed_pays (by positivity) (by simpa using cutBound)
  · intro a _
    rw [labels a]
    exact ancestry _
  · intro a _ d _ eq
    change (gridCut (gridSlot a),W.label a) = (gridCut (gridSlot d),W.label d) at eq
    rw [labels a,labels d] at eq
    exact Fin.ext (by simpa only [Fin.coe_cast] using congrArg Fin.val (unique eq))
  · exact fun a ha ↦ seedPaid a (earlier a ha)
  · exact fun a ha ↦ single a (earlier a ha)

end SelectedGridReturns

end WeightReturns

section PaidReturns
variable [Fintype «ι»] [T2Space M]
variable (site : (MixedPhysicalSite κ «ι» n M)) (phase : κ → M → ℝ) (wave : κ → ℝ)
local notation "Lᵣ" => site.withMaterialPhases phase wave
variable {g : ℕ} {U V Z : (MixedPhysicalWeight κ n M)} {i : Fin 3} {prices : ℝ × ℝ}
variable (s : PaidQuarticStage (site.withMaterialPhases phase wave) g U V Z i prices)
local notation "outᵣ" => s.output
local notation "tabᵣ" => (fun b ↦ WeightCarrierTable.integer (outᵣ).weight (outᵣ).label ((Lᵣ).phase b) ((Lᵣ).wavelength b))

/-- Observe the return modes of the weight carried by a paid stage. -/
theorem PaidQuarticStage.returned_velocity_mode_window
    (N : ℕ) (v : Pos) (hv : (v:ℝ) ≤ 1) (source : Fin (outᵣ).weight.count → «ι»)
    (domain samples body : Fin (outᵣ).weight.count → Set X)
    (geometry : ∀ a, IsOpen (domain a) ∧ body a ⊆ samples a ∧ samples a ⊆ domain a ∧
      domain a ⊆ ((Lᵣ).chart (source a)).target ∧ ((Lᵣ).chart (source a)).symm '' body a ⊆ (Lᵣ).window (source a))
    (support : ∀ a, tsupport ((outᵣ).weight.realField a) ∪ tsupport ((outᵣ).weight.imagField a) ⊆
      ((Lᵣ).chart (source a)).symm '' body a)
    (fee : Fin (outᵣ).weight.count → ℝ)
    (native : ∀ a, let e := (Lᵣ).chart (source a)
      ForcingJet N v (domain a) (samples a) (fun x ↦ (fullIntegerVelocityOperators (tabᵣ (source a)) e x (some a)).1) (fee a) ∧
      ForcingJet N v (domain a) (samples a) (fun x ↦ (fullIntegerVelocityOperators (tabᵣ (source a)) e x (some a)).2) (fee a))
    (chart : ℝ≥0) (chartBudget : returnedVelocityChartPrice
      ((Lᵣ).atlas.returnedVelocityTransition (Lᵣ).window (Lᵣ).closed (Lᵣ).inside N) N ≤ chart)
    (modeRate : ForcingSeedRate) (τ : ℝ) (degree : ℕ) (b : «ι») (z : X) (hz : z ∈ (Lᵣ).obs b)
    (spend : modeRate.Pays (Lᵣ).amplitude (Lᵣ).δ τ degree
      (∑ a ∈ activeIntegerPacketModes (Lᵣ).chart source body b z,fee a)) :
    ∃ O : Set X, ∃ fees : Fin (outᵣ).weight.count → ℝ, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lᵣ).chart b).target ∧
      (∀ a, ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).1) (fees a) ∧
        ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).2) (fees a)) ∧
      ((ForcingSeedRate.fixed chart).times modeRate).Pays (Lᵣ).amplitude (Lᵣ).δ τ degree (∑ a,fees a) :=
  MixedPhysicalWeight.returned_velocity_mode_window s.output site phase wave N v hv source domain samples body
    geometry support fee native chart chartBudget modeRate τ degree b z hz spend

/-- Adjoin the mean of the same stage output to its observed return modes. -/
theorem PaidQuarticStage.returned_velocity_window_of_modes
    (N : ℕ) (v : Pos) (meanRate modeRate : ForcingSeedRate) {τ : ℝ} (hτ : 0 ≤ τ) (degree : ℕ)
    (b : «ι») (z : X) (meanFee : ℝ) (meanPaid : meanRate.Pays (Lᵣ).amplitude (Lᵣ).δ τ degree meanFee)
    (meanJet : ∀ t ≤ N, (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1) ((outᵣ).weight.mean ∘ (((Lᵣ).chart b).symm : X → M)) z‖ ≤ meanFee)
    (O : Set X) (f : Fin (outᵣ).weight.count → ℝ) (opened : IsOpen O) (hit : z ∈ O) (target : O ⊆ ((Lᵣ).chart b).target)
    (rows : ∀ a, ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).1) (f a) ∧
      ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).2) (f a))
    (pay : modeRate.Pays (Lᵣ).amplitude (Lᵣ).δ τ degree (∑ a,f a)) :
    ∃ fees : Option (Fin (outᵣ).weight.count) → ℝ, FullVelocityJetTable (tabᵣ b) ((Lᵣ).chart b) N v O {z} fees ∧
      (meanRate.plus modeRate).Pays (Lᵣ).amplitude (Lᵣ).δ τ degree (∑ a,fees a) :=
  MixedPhysicalWeight.returned_velocity_window_of_modes s.output site phase wave N v meanRate modeRate hτ
    degree b z meanFee meanPaid meanJet O f opened hit target rows pay

/-- Observe the mean of this paid return using the same certificate that prices
its weights. Its native width is δ. Reading it at v charges the width ratio
at order N, in addition to the original stage loss and the observed mode fees. -/
theorem PaidQuarticStage.returned_velocity_window_of_weight_prices
    (earlierB : 1 ≤ i.val → (Lᵣ).uses V ((Lᵣ).forcing U U U 0))
    (earlierZ : 2 ≤ i.val → (Lᵣ).uses Z ((Lᵣ).forcing U V U 1))
    (N : ℕ) (grade : N ≤ g+2) (v : Pos) (modeRate : ForcingSeedRate) (τ : ℝ)
    (b : «ι») (z : X) (hz : z ∈ (Lᵣ).obs b)
    (O : Set X) (f : Fin (outᵣ).weight.count → ℝ) (opened : IsOpen O) (hit : z ∈ O)
    (target : O ⊆ ((Lᵣ).chart b).target)
    (rows : ∀ a, ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).1) (f a) ∧
      ForcingJet N v O {z} (fun x ↦ (fullIntegerVelocityOperators (tabᵣ b) ((Lᵣ).chart b) x (some a)).2) (f a))
    (pay : modeRate.Pays (Lᵣ).amplitude (Lᵣ).δ τ i.succ.val (∑ a,f a)) :
    let gain := |Real.sqrt (Lᵣ).amplitude|^(i.succ.val+1)
    let allowance := prices.1*((Lᵣ).amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*(Lᵣ).δ^(-3*(i.succ.val:ℝ)/2))
    let factor := (max 1 ((v:ℝ)/(Lᵣ).δ))^N
    ∃ fees : Option (Fin (outᵣ).weight.count) → ℝ, FullVelocityJetTable (tabᵣ b) ((Lᵣ).chart b) N v O {z} fees ∧
      (∀ a, fees (some a) = f a) ∧ gain*fees none ≤ factor*allowance ∧
      gain*(∑ a,fees a) ≤ factor*allowance+gain*modeRate.value (Lᵣ).amplitude (Lᵣ).δ τ i.succ.val := by
  classical
  intro gain allowance factor
  obtain ⟨cert⟩ := s.weightPrices earlierB earlierZ b z hz
  have hδ : 0 < (Lᵣ).δ := Real.rpow_pos_of_pos (Lᵣ).positive _
  have hg : 0 ≤ gain := pow_nonneg (abs_nonneg _) _
  have h1 : (1 : ℝ) ≤ max 1 ((v:ℝ)/(Lᵣ).δ) := le_max_left _ _
  have hf : 0 ≤ factor := pow_nonneg (zero_le_one.trans h1) _
  have hm : 0 ≤ cert.meanPrice := (norm_nonneg _).trans cert.mean.1
  have price : gain*cert.meanPrice ≤ allowance := by
    have packet : 0 ≤ ∑ a,cert.packetPrice a :=
      Finset.sum_nonneg fun a _ ↦ (norm_nonneg _).trans (cert.packet a).1
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right packet) hg).trans cert.degree
  let meanFee := factor*cert.meanPrice
  have jet (k : ℕ) (hk : k ≤ N) :
      (v:ℝ)^k*‖iteratedFDeriv ℝ (k+1) ((outᵣ).weight.mean ∘ (((Lᵣ).chart b).symm : X → M)) z‖ ≤ meanFee := by
    have old := cert.mean.2 k (hk.trans grade)
    rw [iteratedFDerivWithin_of_isOpen (k+1) ((Lᵣ).chart b).open_target (target hit)] at old
    have ratio : ((v:ℝ)/(Lᵣ).δ)^k ≤ factor :=
      (pow_le_pow_left₀ (div_nonneg v.property.le hδ.le) (le_max_right _ _) k).trans
        (pow_le_pow_right₀ h1 hk)
    calc
      _ = ((v:ℝ)/(Lᵣ).δ)^k*((Lᵣ).δ^k*‖iteratedFDeriv ℝ (k+1)
          ((outᵣ).weight.mean ∘ (((Lᵣ).chart b).symm : X → M)) z‖) := by
        rw [div_pow]; field_simp [hδ.ne'] <;> ring
      _ ≤ meanFee := mul_le_mul ratio old (mul_nonneg (pow_nonneg hδ.le _) (norm_nonneg _)) hf
  have charge : gain*meanFee ≤ factor*allowance := by
    calc
      _ = factor*(gain*cert.meanPrice) := by dsimp only [meanFee]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left price hf
  refine ⟨Option.elim' meanFee f,MixedPhysicalWeight.returned_velocity_slots_with_mean s.output site phase wave
    N v b z meanFee (mul_nonneg hf hm) jet O f opened hit target rows,fun _ ↦ rfl,charge,?_⟩
  have total : (∑ a, Option.elim' meanFee f a) = meanFee + ∑ a,f a := by
    simp only [Fintype.sum_option,Option.elim',add_comm]
  rw [total,mul_add]
  exact add_le_add charge (mul_le_mul_of_nonneg_left pay.bound hg)

end PaidReturns

section Returned
variable {J Cut S F : Type*} [Fintype J] [DecidableEq J] [Fintype «ι»] [DecidableEq Cut] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Word" => MixedIntegerWord κ «ι» S F n q
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
variable (r m d : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts) (count : ℝ≥0)
variable (P : PhysicalFeedbackParameters n r) (site : (MixedPhysicalSite κ «ι» n M)) (phase : κ → M → ℝ) (wave : κ → ℝ)
variable (U V Z : (MixedPhysicalWeight κ n M)) (i : Fin 2) (k : Fin 3)
local notation "Lₚ" => site.withMaterialPhases phase wave
local notation "g₀" => quarticFeedbackBase m d i.castSucc
local notation "Nₖ" => quarticFeedbackSourceOrder m d k
local notation "τₚ" => (P.β+P.η)
local notation "book" => prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d R K count
local notation "rates" => prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R K count P i.castSucc
local notation "slotRate" => (prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i.castSucc) g₀ d (K.det i.castSucc)).2
local notation "cap" => prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R K
local notation "atlasT" => (Lₚ).atlas.returnedVelocityTransition (Lₚ).window (Lₚ).closed (Lₚ).inside Nₖ
variable {cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U} (S₀ : MixedStageInput (Cut := Cut) (q := q)
  j β basis (site.withMaterialPhases phase wave) (R i.castSucc)
  (prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R K count P i.castSucc)
  (quarticFeedbackBase m d i.castSucc) d U V Z i.castSucc cover)
local notation "out" => S₀.output j β basis
local notation "tab" => (fun b ↦ WeightCarrierTable.integer (out).weight (out).label ((Lₚ).phase b) ((Lₚ).wavelength b))
local notation "rawFee" => mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i.castSucc) g₀ d

private theorem returnedRate_value_mono {A B : ForcingSeedRate} {h δ τ : ℝ} {degree : ℕ}
    (hh : 0 < h) (small : h ≤ 1) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (same : A.coefficient = B.coefficient) (loss : A.loss ≤ B.loss) :
    A.value h δ τ degree ≤ B.value h δ τ degree := by
  have le : (A.loss:ℝ) ≤ (B.loss:ℝ) := by exact_mod_cast loss
  simp only [ForcingSeedRate.value,same]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh small (mul_le_mul_of_nonneg_right (neg_le_neg le) hτ))
    B.coefficient.property) (Real.rpow_nonneg hδ _)

local notation "receivingSlot" => (⟨(slotRate).coefficient,(Nₖ:ℝ≥0)⟩ : ForcingSeedRate)

private theorem returnedSlot_covers_order (earlier : i.castSucc < k) :
    (receivingSlot).loss ≤ (slotRate).loss := by
  rw [(prepaidGridReturn_spec (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis (R i.castSucc) g₀ d (K.det i.castSucc)).2]
  change (Nₖ:ℝ≥0) ≤ ((g₀+2:ℕ):ℝ≥0)
  exact_mod_cast quarticFeedback_earlier_order m d i.castSucc k earlier

/-- The original prepaid offer supplies one fee for the installed word at its
own width. Both rows can then be observed at any later width and grade, with
the corresponding power of the actual ratio. -/
theorem MixedStageInput.purchased_velocity_from_native_width
    (width : (Lₚ).exponent = blockExponent r+2*P.β) (small : (Lₚ).amplitude ≤ cap)
    (a : Fin S₀.count)
    (oldKind : (S₀.words a).exponent = blockExponent r ∨ (S₀.words a).exponent = blockExponent r+2*P.β)
    (floor : (Lₚ).amplitude^P.detLoss ≤ (K.det i.castSucc:ℝ)*(S₀.words a).determinant)
    (symbol : (tab (S₀.words a).source).phase a =
      materialIntegerPhase (S₀.words a).label (S₀.words a).phase (S₀.words a).wavelength) :
    let «D» := S₀.words a
    let ell := Real.sqrt ((Lₚ).amplitude^«D».exponent)
    ∃ nativeFee : ℝ, 0 ≤ nativeFee ∧ nativeFee ≤ «D».seed*(slotRate).value (Lₚ).amplitude (Lₚ).δ 0 1 ∧
      ∀ N ≤ g₀+2, ∀ v : Pos,
      let fee := (max 1 ((v:ℝ)/ell))^N*nativeFee
      ForcingJet N v «D».domain «D».samples
        (fun x ↦ (fullIntegerVelocityOperators (tab «D».source) ((Lₚ).chart «D».source) x (some a)).1) fee ∧
      ForcingJet N v «D».domain «D».samples
        (fun x ↦ (fullIntegerVelocityOperators (tab «D».source) ((Lₚ).chart «D».source) x (some a)).2) fee := by
  intro «D» ell
  let raw := S₀.geometry a
  let e := (Lₚ).chart «D».source
  have he := nativeChart_mem_maximalAtlas ((Lₚ).atlas.smoothChart «D».source) ((Lₚ).center «D».source) (Lₚ).scale
  have smooth := contMDiff_const_rescale (Lₚ).reference (Lₚ).smooth ((Lₚ).scale:ℝ)⁻¹
  have buy := (mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i.castSucc) g₀ d).2.2
  have paid := buy «D» e he (Lₚ).G smooth (Lₚ).slope (Lₚ).amplitude (Lₚ).slope_ne (Lₚ).positive
    (S₀.band a).2.2.1 (S₀.band a).2.1 raw
  obtain ⟨fee,fr,fi,bound⟩ := prepaidGridReturn_at_cell_proportional j β basis r m d R K
    i.castSucc P Lₚ width small «D» e he «D».exponent oldKind «D».exponent 0 0 le_rfl le_rfl
    (Or.inl rfl) (Or.inl rfl) floor raw (rawFee).1 (rawFee).2 paid (out).weight (tab «D».source) a rfl rfl symbol
  refine ⟨fee,fr.budget.2.1,by simpa only [add_zero] using bound,?_⟩
  intro N grade v charge
  exact ⟨fr.change_width grade Subset.rfl Subset.rfl,fi.change_width grade Subset.rfl Subset.rfl⟩

private theorem MixedStageInput.purchased_native_velocity_between_widths
    (width : (Lₚ).exponent = blockExponent r+2*P.β) (small : (Lₚ).amplitude ≤ cap) (earlier : i.castSucc < k)
    (a : Fin S₀.count) (y : ℝ)
    (oldKind : (S₀.words a).exponent = blockExponent r ∨ (S₀.words a).exponent = blockExponent r+2*P.β)
    (baseWidth spread reserve : ℝ) (hs : 0 ≤ spread) (hr : 0 ≤ reserve)
    (oldWidth : (S₀.words a).exponent = baseWidth ∨ (S₀.words a).exponent = baseWidth+2*spread)
    (newWidth : y = baseWidth ∨ y = baseWidth+2*spread)
    (floor : (Lₚ).amplitude^P.detLoss ≤ (K.det i.castSucc:ℝ)*(S₀.words a).determinant)
    (symbol : (tab (S₀.words a).source).phase a =
      materialIntegerPhase (S₀.words a).label (S₀.words a).phase (S₀.words a).wavelength) :
    let «D» := S₀.words a
    let v : Pos := ⟨Real.sqrt ((Lₚ).amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos (Lₚ).positive _)⟩
    ∃ fee : ℝ, (ForcingJet Nₖ v «D».domain «D».samples
      (fun x ↦ (fullIntegerVelocityOperators (tab «D».source) ((Lₚ).chart «D».source) x (some a)).1) fee ∧
      ForcingJet Nₖ v «D».domain «D».samples
        (fun x ↦ (fullIntegerVelocityOperators (tab «D».source) ((Lₚ).chart «D».source) x (some a)).2) fee) ∧
      fee ≤ «D».seed*(receivingSlot).value (Lₚ).amplitude (Lₚ).δ (spread+reserve) 1 := by
  intro «D» v
  obtain ⟨fee,fee0,bound,read⟩ := S₀.purchased_velocity_from_native_width j β basis r m d R K count
    P site phase wave U V Z i width small a oldKind floor symbol
  have rows := read Nₖ (quarticFeedback_earlier_order m d i.castSucc k earlier) v
  refine ⟨_,rows,?_⟩
  have ratio := forcingSeed_width_ratio (Lₚ).positive (Lₚ).small hs hr oldWidth newWidth Nₖ
  apply (mul_le_mul ratio bound fee0 (Real.rpow_nonneg (Lₚ).positive.le _)).trans_eq
  simp only [ForcingSeedRate.value,NNReal.coe_natCast,mul_zero,Real.rpow_zero,mul_one]
  ring

/-- Actual chosen fields of the stage at the next receiving width.
The source-dependent unit multiplier charges each word proportionally
to its own installed seed. Summing the resulting receipts will therefore
use the stage's geometric seed sum instead of its global slot count. -/
theorem MixedStageInput.purchased_native_velocity_at_later_grade
    (width : (Lₚ).exponent = blockExponent r+2*P.β) (small : (Lₚ).amplitude ≤ cap) (earlier : i.castSucc < k)
    (a : Fin S₀.count) (y : ℝ)
    (oldKind : (S₀.words a).exponent = blockExponent r ∨ (S₀.words a).exponent = blockExponent r+2*P.β)
    (newKind : y = blockExponent r ∨ y = blockExponent r+2*P.β)
    (floor : (Lₚ).amplitude^P.detLoss ≤ (K.det i.castSucc:ℝ)*(S₀.words a).determinant)
    (symbol : (tab (S₀.words a).source).phase a =
      materialIntegerPhase (S₀.words a).label (S₀.words a).phase (S₀.words a).wavelength) :
    let «D» := S₀.words a
    let v : Pos := ⟨Real.sqrt ((Lₚ).amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos (Lₚ).positive _)⟩
    ∃ fee : ℝ, (ForcingJet Nₖ v «D».domain «D».samples
      (fun x ↦ (fullIntegerVelocityOperators (tab «D».source) ((Lₚ).chart «D».source) x (some a)).1) fee ∧
      ForcingJet Nₖ v «D».domain «D».samples
        (fun x ↦ (fullIntegerVelocityOperators (tab «D».source) ((Lₚ).chart «D».source) x (some a)).2) fee) ∧
      fee ≤ «D».seed*(slotRate).value (Lₚ).amplitude (Lₚ).δ τₚ 1 := by
  obtain ⟨fee,rows,paid⟩ := S₀.purchased_native_velocity_between_widths j β basis r m d R K count P site phase wave U V Z i k
    width small earlier a y oldKind (blockExponent r) P.β P.η P.beta_pos.le P.eta_pos.le oldKind newKind floor symbol
  have loss := returnedSlot_covers_order (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d R K i k earlier
  exact ⟨fee,rows,paid.trans (mul_le_mul_of_nonneg_left
    (returnedRate_value_mono (A := receivingSlot) (B := slotRate) (Lₚ).positive (Lₚ).small (Real.rpow_nonneg (Lₚ).positive.le _)
      (add_nonneg P.beta_pos.le P.eta_pos.le) rfl loss) (S₀.geometry a).seed_pos.le)⟩

/-- The installed word and the receiver have the same physical width. The
original amplitude, determinant, gain, seed and physical delta still pay
the return. Only the comparison of the two widths uses zero spread. -/
theorem MixedStageInput.purchased_native_velocity_at_same_width
    (width : (Lₚ).exponent = blockExponent r+2*P.β) (small : (Lₚ).amplitude ≤ cap) (earlier : i.castSucc < k)
    (a : Fin S₀.count) (y : ℝ)
    (oldKind : (S₀.words a).exponent = blockExponent r ∨ (S₀.words a).exponent = blockExponent r+2*P.β)
    (sameWidth : (S₀.words a).exponent = y)
    (floor : (Lₚ).amplitude^P.detLoss ≤ (K.det i.castSucc:ℝ)*(S₀.words a).determinant)
    (symbol : (tab (S₀.words a).source).phase a =
      materialIntegerPhase (S₀.words a).label (S₀.words a).phase (S₀.words a).wavelength) :
    let «D» := S₀.words a
    let v : Pos := ⟨Real.sqrt ((Lₚ).amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos (Lₚ).positive _)⟩
    ∃ fee : ℝ, (ForcingJet Nₖ v «D».domain «D».samples
      (fun x ↦ (fullIntegerVelocityOperators (tab «D».source) ((Lₚ).chart «D».source) x (some a)).1) fee ∧
      ForcingJet Nₖ v «D».domain «D».samples
        (fun x ↦ (fullIntegerVelocityOperators (tab «D».source) ((Lₚ).chart «D».source) x (some a)).2) fee) ∧
      fee ≤ «D».seed*(ForcingSeedRate.fixed (slotRate).coefficient).value (Lₚ).amplitude (Lₚ).δ τₚ 1 := by
  have h := S₀.purchased_native_velocity_between_widths j β basis r m d R K count P site phase wave U V Z i k
    width small earlier a y oldKind y 0 0 le_rfl le_rfl (Or.inl sameWidth) (Or.inl rfl) floor symbol
  have price : (receivingSlot).value (Lₚ).amplitude (Lₚ).δ (0+0) 1 =
      (ForcingSeedRate.fixed (slotRate).coefficient).value (Lₚ).amplitude (Lₚ).δ τₚ 1 := by
    simp [ForcingSeedRate.value,ForcingSeedRate.fixed]
  obtain ⟨fee,jets,bound⟩ := h
  exact ⟨fee,jets,by rwa [price] at bound⟩

theorem prepaidGridBook_returned :
    (book).2 i.succ = (K.mean i).plus (mixedActiveSeedRate (i.val+2) K.primaryCount (ForcingSeedRate.fixed count)
      ((ForcingSeedRate.fixed (K.chart i)).times (((book).1 i.castSucc).positiveRate.times slotRate))) := by
  fin_cases i <;> rfl

private theorem MixedStageInput.returned_velocity_mode_window_of_native
    (y : ℝ) (newKind : y = blockExponent r ∨ y = blockExponent r+2*P.β)
    (slot : ForcingSeedRate)
    (nativeFee : ∀ a : Fin S₀.count,
      let «D» := S₀.words a
      let v : Pos := ⟨Real.sqrt ((Lₚ).amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos (Lₚ).positive _)⟩
      ∃ fee : ℝ, (ForcingJet Nₖ v «D».domain «D».samples
        (fun x ↦ (fullIntegerVelocityOperators (tab «D».source) ((Lₚ).chart «D».source) x (some a)).1) fee ∧
        ForcingJet Nₖ v «D».domain «D».samples
          (fun x ↦ (fullIntegerVelocityOperators (tab «D».source) ((Lₚ).chart «D».source) x (some a)).2) fee) ∧
        fee ≤ «D».seed*slot.value (Lₚ).amplitude (Lₚ).δ τₚ 1)
    (earlierB : 1 ≤ i.castSucc.val → (Lₚ).uses V ((Lₚ).forcing U U U 0))
    (primary : cover.countRate ≤ K.primaryCount.coefficient) (loss : (cover.loss:ℝ) ≤ (K.primaryCount.loss:ℝ)*τₚ)
    (chartBudget : returnedVelocityChartPrice atlasT Nₖ ≤ K.chart i)
    (b : «ι») (z : X) (hz : z ∈ (Lₚ).obs b) :
    let v : Pos := ⟨Real.sqrt ((Lₚ).amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos (Lₚ).positive _)⟩
    ∃ O : Set X, ∃ fees : Fin (out).weight.count → ℝ, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lₚ).chart b).target ∧
      (∀ a, ForcingJet Nₖ v O {z} (fun x ↦ (fullIntegerVelocityOperators (tab b) ((Lₚ).chart b) x (some a)).1) (fees a) ∧
        ForcingJet Nₖ v O {z} (fun x ↦ (fullIntegerVelocityOperators (tab b) ((Lₚ).chart b) x (some a)).2) (fees a)) ∧
      (mixedActiveSeedRate (i.val+2) K.primaryCount (ForcingSeedRate.fixed count)
        ((ForcingSeedRate.fixed (K.chart i)).times (((book).1 i.castSucc).positiveRate.times slot))).Pays
        (Lₚ).amplitude (Lₚ).δ τₚ (i.val+1) (∑ a,fees a) := by
  classical
  intro v
  let active := activeIntegerPacketModes (Lₚ).chart (fun a ↦ (S₀.words a).source) (fun a ↦ (S₀.words a).body) b z
  have hw : (v:ℝ) ≤ 1 := by
    have y0 : 0 ≤ y := by
      rcases newKind with eq | eq
      · rw [eq]; exact (blockExponent_pos r).le
      · rw [eq]; linarith only [blockExponent_pos r,P.beta_pos]
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one (Lₚ).positive.le (Lₚ).small y0)).trans_eq Real.sqrt_one
  choose fee jets single using nativeFee
  let incoming := ((book).1 i.castSucc).positiveRate
  have bodyOut (a : Fin S₀.count) : (S₀.words a).body ⊆ (S₀.words a).outerBody :=
    mixedWordBody_subset (S₀.words a).forcing (S₀.geometry a).compact.isClosed (S₀.geometry a).input.2.2.1
  have target : z ∈ ((Lₚ).chart b).target := nativeOuterCutoff_support_in_chart ((Lₚ).atlas.supportCutoff b) _ _ hz
  obtain ⟨patch,opened,hit,nearby⟩ :=
    exists_primary_patch_at_observation (Lₚ).chart cover.source cover.body cover.closed b z target
  let O := patch ∩ ((Lₚ).chart b).target
  have openO : IsOpen O := opened.inter ((Lₚ).chart b).open_target
  let pool := integerObservedPrimaries (Lₚ).chart cover.source cover.body cover.primary b z
  have one (y : X) (hy : y ∈ O) := grid_velocities Lₚ U pool 1 b y (by
    intro a hySupport
    have inBody := hySupport.elim (fun hx ↦ cover.realBody a hx) (fun hx ↦ cover.imagBody a hx)
    have localSlot := nearby y hy.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ a,inBody⟩)
    exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters pool _).2
      (Or.inr ⟨cover.primary a,Finset.mem_image.mpr ⟨a,localSlot,rfl⟩,cover.label a⟩)))
  have two (need : 1 ≤ i.castSucc.val) (y : X) (hy : y ∈ O) := grid_velocities Lₚ V pool 2 b y
    (grid_returned_label Lₚ V U U U 0 pool b O (earlierB need b O openO Set.inter_subset_right)
      one (fun bad ↦ by omega) (fun bad ↦ by omega) y hy)
  have letters (a : Fin S₀.count) (ha : a ∈ active) : (out).label a ∈ integerPrimaryWords pool (i.val+2) :=
    (S₀.words a).body_character j ((Lₚ).chart (S₀.words a).source) ((Lₚ).chart b) (S₀.geometry a).inChart
      ((bodyOut a).trans ((S₀.geometry a).sampledBody.trans ((S₀.geometry a).sample.trans (S₀.geometry a).inChart)))
      (U.carriers ((Lₚ).phase b) ((Lₚ).wavelength b)) (V.carriers ((Lₚ).phase b) ((Lₚ).wavelength b))
      (Z.carriers ((Lₚ).phase b) ((Lₚ).wavelength b)) i.castSucc pool openO ⟨hit,target⟩ target
      (Finset.mem_filter.mp ha).2 one two (fun bad ↦ by have hi := i.isLt; change 2 ≤ i.val at bad; omega)
      (S₀.mask a) (fun y hy inChart _ ↦ S₀.reads b a y hy inChart)
  have primaryPaid : K.primaryCount.Pays (Lₚ).amplitude (Lₚ).δ τₚ 0 (pool.card:ℝ) := by
    refine ⟨Nat.cast_nonneg _,le_trans ?_ ((cover.count b z hz).trans ?_)⟩
    · dsimp only [pool]
      exact_mod_cast integerObservedPrimaries_card (Lₚ).chart cover.source cover.body cover.primary b z
    · simpa [ForcingSeedRate.value] using mul_le_mul (by exact_mod_cast primary :
          (cover.countRate:ℝ) ≤ K.primaryCount.coefficient)
        (Real.rpow_le_rpow_of_exponent_ge (Lₚ).positive (Lₚ).small
          (by linarith only [loss] : -(K.primaryCount.loss:ℝ)*τₚ ≤ -(cover.loss:ℝ)))
        (Real.rpow_nonneg (Lₚ).positive.le _) K.primaryCount.coefficient.2
  apply MixedPhysicalWeight.returned_velocity_mode_window_of_occupied_seeds (S₀.output j β basis) site phase wave
    Nₖ v hw (fun a ↦ (S₀.words a).source)
    (fun a ↦ (S₀.words a).domain) (fun a ↦ (S₀.words a).samples) (fun a ↦ (S₀.words a).body)
    (fun a ↦ ⟨(S₀.geometry a).openDomain,(bodyOut a).trans (S₀.geometry a).sampledBody,
      (S₀.geometry a).sample,(S₀.geometry a).inChart,(Set.image_mono (bodyOut a)).trans (S₀.inWindow a)⟩)
    (fun a _ h ↦ h.elim (fun hx ↦ (S₀.piece j β basis a).paid.realSupport hx) (fun hx ↦ (S₀.piece j β basis a).paid.imagSupport hx))
    fee jets (K.chart i) chartBudget (fun a ↦ (S₀.words a).seed) S₀.cut pool (i.val+2) i.val
    K.primaryCount (ForcingSeedRate.fixed count) incoming slot τₚ (add_nonneg P.beta_pos.le P.eta_pos.le) b z hz primaryPaid
  · apply ForcingSeedRate.fixed_pays (Nat.cast_nonneg _)
    have hcc := S₀.cutCount b z hz
    simp only [prepaidGridRates,ForcingSeedRate.stageRates,prepaidGridBase,neg_zero,Real.rpow_zero,mul_one] at hcc
    refine le_trans (le_of_eq ?_) hcc
    congr 1; congr 1; ext x; simp
  · exact letters
  · exact S₀.unique.injOn
  · intro a _
    refine ⟨(S₀.geometry a).seed_pos.le,?_⟩
    simpa only [incoming,ForcingSeedRate.value,prepaidGridRates,ForcingSeedRate.stageRates,
      ForcingSeedRate.positiveRate,neg_mul,Fin.val_castSucc] using S₀.seedBound a
  · exact fun a _ ↦ single a

/-- The actual nonmean velocity slots share an observer window and a total
price obtained from the occupied returned words. -/
theorem MixedStageInput.returned_velocity_mode_window_at_receiving_order
    (width : (Lₚ).exponent = blockExponent r+2*P.β) (small : (Lₚ).amplitude ≤ cap) (earlier : i.castSucc < k)
    (y : ℝ) (newKind : y = blockExponent r ∨ y = blockExponent r+2*P.β)
    (oldKind : ∀ a, (S₀.words a).exponent = blockExponent r ∨ (S₀.words a).exponent = blockExponent r+2*P.β)
    (floor : ∀ a, (Lₚ).amplitude^P.detLoss ≤ (K.det i.castSucc:ℝ)*(S₀.words a).determinant)
    (symbols : ∀ a, (tab (S₀.words a).source).phase a =
      materialIntegerPhase (S₀.words a).label (S₀.words a).phase (S₀.words a).wavelength)
    (earlierB : 1 ≤ i.castSucc.val → (Lₚ).uses V ((Lₚ).forcing U U U 0))
    (primary : cover.countRate ≤ K.primaryCount.coefficient) (loss : (cover.loss:ℝ) ≤ (K.primaryCount.loss:ℝ)*τₚ)
    (chartBudget : returnedVelocityChartPrice atlasT Nₖ ≤ K.chart i)
    (b : «ι») (z : X) (hz : z ∈ (Lₚ).obs b) :
    let v : Pos := ⟨Real.sqrt ((Lₚ).amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos (Lₚ).positive _)⟩
    ∃ O : Set X, ∃ fees : Fin (out).weight.count → ℝ, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lₚ).chart b).target ∧
      (∀ a, ForcingJet Nₖ v O {z} (fun x ↦ (fullIntegerVelocityOperators (tab b) ((Lₚ).chart b) x (some a)).1) (fees a) ∧
        ForcingJet Nₖ v O {z} (fun x ↦ (fullIntegerVelocityOperators (tab b) ((Lₚ).chart b) x (some a)).2) (fees a)) ∧
      (mixedActiveSeedRate (i.val+2) K.primaryCount (ForcingSeedRate.fixed count)
        ((ForcingSeedRate.fixed (K.chart i)).times (((book).1 i.castSucc).positiveRate.times receivingSlot))).Pays
        (Lₚ).amplitude (Lₚ).δ τₚ (i.val+1) (∑ a,fees a) := by
  apply S₀.returned_velocity_mode_window_of_native j β basis r m d R K count P site phase wave U V Z i k
    y newKind receivingSlot _ earlierB primary loss chartBudget b z hz
  intro a
  exact S₀.purchased_native_velocity_between_widths j β basis r m d R K count P site phase wave U V Z i k
    width small earlier a y (oldKind a) (blockExponent r) P.β P.η P.beta_pos.le P.eta_pos.le
    (oldKind a) newKind (floor a) (symbols a)

/-- The original stage book pays these same occupied fees because its preselected
slot loss covers the receiving order. -/
theorem MixedStageInput.returned_velocity_mode_window
    (width : (Lₚ).exponent = blockExponent r+2*P.β) (small : (Lₚ).amplitude ≤ cap) (earlier : i.castSucc < k)
    (y : ℝ) (newKind : y = blockExponent r ∨ y = blockExponent r+2*P.β)
    (oldKind : ∀ a, (S₀.words a).exponent = blockExponent r ∨ (S₀.words a).exponent = blockExponent r+2*P.β)
    (floor : ∀ a, (Lₚ).amplitude^P.detLoss ≤ (K.det i.castSucc:ℝ)*(S₀.words a).determinant)
    (symbols : ∀ a, (tab (S₀.words a).source).phase a =
      materialIntegerPhase (S₀.words a).label (S₀.words a).phase (S₀.words a).wavelength)
    (earlierB : 1 ≤ i.castSucc.val → (Lₚ).uses V ((Lₚ).forcing U U U 0))
    (primary : cover.countRate ≤ K.primaryCount.coefficient) (loss : (cover.loss:ℝ) ≤ (K.primaryCount.loss:ℝ)*τₚ)
    (chartBudget : returnedVelocityChartPrice atlasT Nₖ ≤ K.chart i)
    (b : «ι») (z : X) (hz : z ∈ (Lₚ).obs b) :
    let v : Pos := ⟨Real.sqrt ((Lₚ).amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos (Lₚ).positive _)⟩
    ∃ O : Set X, ∃ fees : Fin (out).weight.count → ℝ, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lₚ).chart b).target ∧
      (∀ a, ForcingJet Nₖ v O {z} (fun x ↦ (fullIntegerVelocityOperators (tab b) ((Lₚ).chart b) x (some a)).1) (fees a) ∧
        ForcingJet Nₖ v O {z} (fun x ↦ (fullIntegerVelocityOperators (tab b) ((Lₚ).chart b) x (some a)).2) (fees a)) ∧
      (mixedActiveSeedRate (i.val+2) K.primaryCount (ForcingSeedRate.fixed count)
        ((ForcingSeedRate.fixed (K.chart i)).times (((book).1 i.castSucc).positiveRate.times slotRate))).Pays
        (Lₚ).amplitude (Lₚ).δ τₚ (i.val+1) (∑ a,fees a) := by
  obtain ⟨O,fees,openO,hit,target,jets,paid⟩ := S₀.returned_velocity_mode_window_at_receiving_order
    j β basis r m d R K count P site phase wave U V Z i k width small earlier y newKind oldKind floor symbols
    earlierB primary loss chartBudget b z hz
  refine ⟨O,fees,openO,hit,target,jets,paid.nonneg,paid.bound.trans ?_⟩
  refine returnedRate_value_mono (Lₚ).positive (Lₚ).small (Real.rpow_nonneg (Lₚ).positive.le _)
    (add_nonneg P.beta_pos.le P.eta_pos.le) rfl ?_
  have loss := returnedSlot_covers_order (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d R K i k earlier
  dsimp only [mixedActiveSeedRate, ForcingSeedRate.times, ForcingSeedRate.fixed]
  gcongr

/-- The native word fees at the receiving width use the original selected seed sum. -/
theorem MixedStageInput.returned_velocity_mode_window_same_width
    (width : (Lₚ).exponent = blockExponent r+2*P.β) (small : (Lₚ).amplitude ≤ cap) (earlier : i.castSucc < k)
    (y : ℝ) (newKind : y = blockExponent r ∨ y = blockExponent r+2*P.β)
    (sameWidth : ∀ a, (S₀.words a).exponent = y)
    (floor : ∀ a, (Lₚ).amplitude^P.detLoss ≤ (K.det i.castSucc:ℝ)*(S₀.words a).determinant)
    (symbols : ∀ a, (tab (S₀.words a).source).phase a =
      materialIntegerPhase (S₀.words a).label (S₀.words a).phase (S₀.words a).wavelength)
    (earlierB : 1 ≤ i.castSucc.val → (Lₚ).uses V ((Lₚ).forcing U U U 0))
    (primary : cover.countRate ≤ K.primaryCount.coefficient) (loss : (cover.loss:ℝ) ≤ (K.primaryCount.loss:ℝ)*τₚ)
    (chartBudget : returnedVelocityChartPrice atlasT Nₖ ≤ K.chart i)
    (b : «ι») (z : X) (hz : z ∈ (Lₚ).obs b) :
    let v : Pos := ⟨Real.sqrt ((Lₚ).amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos (Lₚ).positive _)⟩
    ∃ O : Set X, ∃ fees : Fin (out).weight.count → ℝ, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lₚ).chart b).target ∧
      (∀ a, ForcingJet Nₖ v O {z} (fun x ↦ (fullIntegerVelocityOperators (tab b) ((Lₚ).chart b) x (some a)).1) (fees a) ∧
        ForcingJet Nₖ v O {z} (fun x ↦ (fullIntegerVelocityOperators (tab b) ((Lₚ).chart b) x (some a)).2) (fees a)) ∧
      (mixedActiveSeedRate (i.val+2) K.primaryCount (ForcingSeedRate.fixed count)
        ((ForcingSeedRate.fixed (K.chart i)).times (((book).1 i.castSucc).positiveRate.times (ForcingSeedRate.fixed (slotRate).coefficient)))).Pays
        (Lₚ).amplitude (Lₚ).δ τₚ (i.val+1) (∑ a,fees a) := by
  apply S₀.returned_velocity_mode_window_of_native j β basis r m d R K count P site phase wave U V Z i k
    y newKind (ForcingSeedRate.fixed (slotRate).coefficient) _ earlierB primary loss chartBudget b z hz
  intro a
  exact S₀.purchased_native_velocity_at_same_width j β basis r m d R K count P site phase wave U V Z i k
    width small earlier a y (by rw [sameWidth a]; exact newKind) (sameWidth a) (floor a) (symbols a)

/-- Local input for the next quartic solve, obtained from this stage's
chosen physical positions and C's slow derivative price for their actual
mean. The only chart-rate comparison involves the precomputed atlas
price. The rank of the search palette on an entire cell is never used. -/
theorem MixedStageInput.returned_velocity_window
    (width : (Lₚ).exponent = blockExponent r+2*P.β) (small : (Lₚ).amplitude ≤ cap) (earlier : i.castSucc < k)
    (y : ℝ) (newKind : y = blockExponent r ∨ y = blockExponent r+2*P.β)
    (oldKind : ∀ a, (S₀.words a).exponent = blockExponent r ∨ (S₀.words a).exponent = blockExponent r+2*P.β)
    (floor : ∀ a, (Lₚ).amplitude^P.detLoss ≤ (K.det i.castSucc:ℝ)*(S₀.words a).determinant)
    (symbols : ∀ a, (tab (S₀.words a).source).phase a =
      materialIntegerPhase (S₀.words a).label (S₀.words a).phase (S₀.words a).wavelength)
    (earlierB : 1 ≤ i.castSucc.val → (Lₚ).uses V ((Lₚ).forcing U U U 0))
    (primary : cover.countRate ≤ K.primaryCount.coefficient) (loss : (cover.loss:ℝ) ≤ (K.primaryCount.loss:ℝ)*τₚ)
    (chartBudget : returnedVelocityChartPrice atlasT Nₖ ≤ K.chart i)
    (b : «ι») (z : X) (hz : z ∈ (Lₚ).obs b) (meanFee : ℝ)
    (meanPaid : (K.mean i).Pays (Lₚ).amplitude (Lₚ).δ τₚ (i.val+1) meanFee) :
    let v : Pos := ⟨Real.sqrt ((Lₚ).amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos (Lₚ).positive _)⟩
    (∀ t ≤ Nₖ, (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1) ((finiteNormalMean Finset.univ S₀.summands).field ∘
      (((Lₚ).chart b).symm : X → M)) z‖ ≤ meanFee) →
    ∃ O : Set X, ∃ fees : Option (Fin (out).weight.count) → ℝ, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lₚ).chart b).target ∧
      FullVelocityJetTable (tab b) ((Lₚ).chart b) Nₖ v O {z} fees ∧
      ((book).2 i.succ).Pays (Lₚ).amplitude (Lₚ).δ τₚ (i.val+1) (∑ a,fees a) := by
  intro v meanJet
  obtain ⟨O,f,opened,hit,target,rows,pay⟩ :=
    S₀.returned_velocity_mode_window j β basis r m d R K count P site phase wave U V Z i k
      width small earlier y newKind oldKind floor symbols earlierB primary loss chartBudget b z hz
  obtain ⟨fees,full,spend⟩ :=
    MixedPhysicalWeight.returned_velocity_window_of_modes (S₀.output j β basis) site phase wave
      Nₖ v (K.mean i) _ (add_nonneg P.beta_pos.le P.eta_pos.le) (i.val+1) b z
      meanFee meanPaid meanJet O f opened hit target rows pay
  refine ⟨O,fees,opened,hit,target,full,?_⟩
  rw [prepaidGridBook_returned j β basis m d R K count i]
  exact spend

/-- The complete observer table for words installed at the receiving width.
The mean fee and occupied seed sum use their original positive-loss (rates). -/
theorem MixedStageInput.returned_velocity_window_same_width
    (width : (Lₚ).exponent = blockExponent r+2*P.β) (small : (Lₚ).amplitude ≤ cap) (earlier : i.castSucc < k)
    (y : ℝ) (newKind : y = blockExponent r ∨ y = blockExponent r+2*P.β)
    (sameWidth : ∀ a, (S₀.words a).exponent = y)
    (floor : ∀ a, (Lₚ).amplitude^P.detLoss ≤ (K.det i.castSucc:ℝ)*(S₀.words a).determinant)
    (symbols : ∀ a, (tab (S₀.words a).source).phase a =
      materialIntegerPhase (S₀.words a).label (S₀.words a).phase (S₀.words a).wavelength)
    (earlierB : 1 ≤ i.castSucc.val → (Lₚ).uses V ((Lₚ).forcing U U U 0))
    (primary : cover.countRate ≤ K.primaryCount.coefficient) (loss : (cover.loss:ℝ) ≤ (K.primaryCount.loss:ℝ)*τₚ)
    (chartBudget : returnedVelocityChartPrice atlasT Nₖ ≤ K.chart i)
    (b : «ι») (z : X) (hz : z ∈ (Lₚ).obs b) (meanFee : ℝ)
    (meanPaid : (K.mean i).Pays (Lₚ).amplitude (Lₚ).δ τₚ (i.val+1) meanFee) :
    let v : Pos := ⟨Real.sqrt ((Lₚ).amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos (Lₚ).positive _)⟩
    (∀ t ≤ Nₖ, (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1) ((finiteNormalMean Finset.univ S₀.summands).field ∘
      (((Lₚ).chart b).symm : X → M)) z‖ ≤ meanFee) →
    ∃ O : Set X, ∃ fees : Option (Fin (out).weight.count) → ℝ, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lₚ).chart b).target ∧
      FullVelocityJetTable (tab b) ((Lₚ).chart b) Nₖ v O {z} fees ∧
      ((K.mean i).plus (mixedActiveSeedRate (i.val+2) K.primaryCount (ForcingSeedRate.fixed count)
        ((ForcingSeedRate.fixed (K.chart i)).times
          (((book).1 i.castSucc).positiveRate.times (ForcingSeedRate.fixed (slotRate).coefficient))))).Pays (Lₚ).amplitude (Lₚ).δ τₚ (i.val+1) (∑ a,fees a) := by
  intro v meanJet
  obtain ⟨O,f,opened,hit,target,rows,pay⟩ :=
    S₀.returned_velocity_mode_window_same_width j β basis r m d R K count P site phase wave U V Z i k
      width small earlier y newKind sameWidth floor symbols earlierB primary loss chartBudget b z hz
  obtain ⟨fees,full,spend⟩ :=
    MixedPhysicalWeight.returned_velocity_window_of_modes (S₀.output j β basis) site phase wave
      Nₖ v (K.mean i) _ (add_nonneg P.beta_pos.le P.eta_pos.le) (i.val+1) b z
      meanFee meanPaid meanJet O f opened hit target rows pay
  exact ⟨O,fees,opened,hit,target,full,spend⟩

end Returned

#print axioms ForcingJet.velocity_pullback
#print axioms MixedPhysicalWeight.material_operators_overlap
#print axioms returnedVelocity_at_observer
#print axioms returnedVelocityAtlasBudget_covers
#print axioms MixedStageInput.purchased_velocity_from_native_width
#print axioms MixedStageInput.returned_velocity_mode_window_at_receiving_order
#print axioms MixedStageInput.purchased_native_velocity_at_later_grade
#print axioms MixedPhysicalWeight.returned_velocity_mode_window
#print axioms MixedPhysicalWeight.returned_velocity_mode_window_of_occupied_seeds
#print axioms MixedPhysicalWeight.returned_velocity_mode_window_on_selected_grid
#print axioms MixedPhysicalWeight.returned_velocity_window_of_modes
#print axioms PaidQuarticStage.returned_velocity_mode_window
#print axioms PaidQuarticStage.returned_velocity_window_of_modes
#print axioms PaidQuarticStage.returned_velocity_window_of_weight_prices
#print axioms MixedStageInput.returned_velocity_mode_window
#print axioms MixedStageInput.returned_velocity_window
#print axioms MixedStageInput.purchased_native_velocity_at_same_width
#print axioms MixedStageInput.returned_velocity_window_same_width
#print axioms MixedIntegerWord.prepaid_input_on_mask
#print axioms MixedIntegerWord.prepaid_geometry_on_mask

end CriticalEmbedding.Convergence
end
