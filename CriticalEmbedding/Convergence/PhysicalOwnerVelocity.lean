import CriticalEmbedding.Convergence.Smoothing.CompactNativeTransitions
import CriticalEmbedding.Convergence.PhysicalCarrierObservationWindows

/-! Transport the sum of the actual observed velocity costs to an owner
chart and use it to pay for both masked dual rows at each occupied grade. -/

noncomputable section
open Set Function Filter Manifold IsManifold GlobalEmbedding.Paper
open scoped Classical ContDiff Topology BigOperators NNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {a : ℝ // 0 < a}

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Convergence.Smoothing Endpoint Installation Correction.Phase1
variable {L : Type*} [Fintype L]
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
local notation "Key" => (ℕ ⊕ ℕ)

/-- A common derivative bound chosen independently of the native scale. -/
def registeredOwnerTransition (atlas : BufferedScalarAtlas L n M)
    (geometry : MixedPriceGeometry atlas) (N : ℕ) : ℝ :=
  (compact_material_native_transition_price atlas.chart atlas.smoothChart geometry.window
    (fun i => (geometry.closed i).isCompact) geometry.inside (N+1)).choose

variable [DecidableEq L]

/-- The transition bill depends on the fixed atlas windows and the
requested velocity order, before choosing a cell or an angular node. -/
def registeredOwnerVelocityPrice (atlas : BufferedScalarAtlas L n M)
    (geometry : MixedPriceGeometry atlas) (N : ℕ) : ℝ≥0 :=
  returnedVelocityChartPrice (registeredOwnerTransition atlas geometry N).toNNReal N

/-- Use the actual observation at the given grid chart. Only the
physical window and target are needed on the receiving chart. -/
theorem registered_owner_velocity_at_sample
    (site : Site) (phase : Key → M → ℝ) (wave : Key → ℝ) (W : Weight)
    (a : L) (z : X) (target : z ∈ (site.chart a).target)
    (own : (site.chart a).symm z ∈ site.window a)
    (o : L) (win : (site.chart a).symm z ∈ site.window o)
    (sample : site.chart o ((site.chart a).symm z) ∈ site.obs o)
    {N J : ℕ} (lower : N ≤ J) {v b : Pos} (fit : (v:ℝ) ≤ b) (small : (v:ℝ) ≤ 1)
    {rate : ForcingSeedRate} {τ : ℝ} {prior : ℕ} :
    let actual := site.withMaterialPhases phase wave
    let tab := WeightCarrierTable.integer W.weight W.label (actual.phase a) (actual.wavelength a)
    let fee := (registeredOwnerVelocityPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N:ℝ) *
      rate.value site.amplitude site.δ τ prior
    (∀ y ∈ site.obs o, actual.observedVelocityWindow W o J b rate τ prior y) →
    ∃ O : Set X, ∃ costs : Option (Fin W.weight.count) → ℝ,
      IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart a).target ∧
      FullVelocityJetTable tab (site.chart a) N v O {z} costs ∧ (∑ l, costs l) ≤ fee := by
  classical
  intro actual tab fee observed
  let x := (site.chart a).symm z
  have hit : x ∈ (site.chart o).source := site.inside o win
  let tr := compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun i => (site.closed i).isCompact) site.inside (N+1)
  let T := tr.choose.toNNReal
  have one : 1 ≤ T := by
    have h₁ : (1:ℝ) ≤ (T:ℝ) := tr.choose_spec.1.trans (Real.le_coe_toNNReal _)
    exact_mod_cast h₁
  let R := (site.chart o : M → X) ∘ ((site.chart a).symm : X → M)
  have changeChart (k : ℕ) (hk : 1 ≤ k) (high : k ≤ N+1) :
      ‖iteratedFDeriv ℝ k R z‖ ≤ (T:ℝ)^k :=
    (tr.choose_spec.2 o a (site.center o) (site.center a) site.scale site.smallScale
      k hk high z target ⟨win,own⟩).trans
        (pow_le_pow_left₀ (zero_le_one.trans tr.choose_spec.1) (Real.le_coe_toNNReal _) _)
  obtain ⟨U,cost,opened,member,_,jets,paid⟩ := observed _ sample
  let A := (returnedVelocityChartPrice T N:ℝ)
  let costs := fun i => A * cost i
  have reduce {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {f : X → V} {C : ℝ} (jet : ForcingJet J b U {R z} f C) : ForcingJet N v U {R z} f C := by
    simpa only [max_eq_left ((div_le_one b.2).mpr fit),one_pow,one_mul] using
      jet.change_width (v:=v) lower (Subset.refl U) (Subset.refl {R z})
  have each (i : Option (Fin W.weight.count)) : ∃ P : Set X, IsOpen P ∧ z ∈ P ∧
      ForcingJet N v P {z} (fun y => (fullIntegerVelocityOperators tab (site.chart a) y i).1) (costs i) ∧
      ForcingJet N v P {z} (fun y => (fullIntegerVelocityOperators tab (site.chart a) y i).2) (costs i) :=
    returnedVelocity_at_observer W site phase wave o a i N v small U {R z} opened z target hit T one
      member (mem_singleton _) changeChart (cost i) ⟨reduce (jets i).1,reduce (jets i).2⟩
  choose P op mem bound using each
  let O := (site.chart a).target ∩ ⋂ i, P i
  refine ⟨O,costs,(site.chart a).open_target.inter (isOpen_iInter_of_finite op),
    ⟨target,mem_iInter.mpr mem⟩,inter_subset_left,?_,?_⟩
  · intro i
    have sub : O ⊆ P i := fun _ hy => mem_iInter.mp hy.2 i
    exact ⟨(bound i).1.restrict_domain sub,(bound i).2.restrict_domain sub⟩
  · unfold costs
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left paid.bound (NNReal.coe_nonneg _)

/-- At a point of the owner window take a single observing chart for
all letters. Transport the paid pair with the full Jacobian, retaining
the sum of the pointwise costs on a common open neighborhood. -/
theorem registered_owner_velocity_window
    (site : Site) (phase : Key → M → ℝ) (wave : Key → ℝ) (W : Weight)
    (carry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
    (a : L) (z : X) (target : z ∈ (site.chart a).target)
    (own : (site.chart a).symm z ∈ site.window a)
    {N J : ℕ} (lower : N ≤ J) {v b : Pos} (fit : (v:ℝ) ≤ b) (small : (v:ℝ) ≤ 1)
    {rate : ForcingSeedRate} {τ : ℝ} {prior : ℕ} :
    let actual := site.withMaterialPhases phase wave
    let tab := WeightCarrierTable.integer W.weight W.label (actual.phase a) (actual.wavelength a)
    let fee := (registeredOwnerVelocityPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N:ℝ) *
      rate.value site.amplitude site.δ τ prior
    (∀ o, ∀ y ∈ site.obs o, actual.observedVelocityWindow W o J b rate τ prior y) →
    ∃ O : Set X, ∃ costs : Option (Fin W.weight.count) → ℝ,
      IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart a).target ∧
      FullVelocityJetTable tab (site.chart a) N v O {z} costs ∧ (∑ l, costs l) ≤ fee := by
  classical
  intro actual tab fee observed
  let x := (site.chart a).symm z
  obtain ⟨o,pos⟩ := site.atlas.part.exists_pos_of_mem (mem_univ x)
  have active : x ∈ tsupport (site.atlas.part o) := subset_tsupport _ pos.ne'
  have sample : site.chart o x ∈ site.obs o := by
    apply site.atlas.native_window_subset_cutoff site.center site.scale site.smallScale o
    apply subset_closure
    exact Metric.mem_thickening_iff.mpr ⟨_,⟨x,active,rfl⟩,by simpa using site.atlas.radius_pos⟩
  exact registered_owner_velocity_at_sample (rate:=rate) (τ:=τ) (prior:=prior)
    site phase wave W a z target own o (carry o active) sample lower fit small (observed o)

/-- Pointwise paid jets glue on their true domain, including its
boundary if a closed subset is subsequently requested. -/
theorem registered_owner_glue {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {v : Pos} {U : Set X} {f : X → V} {fee : ℝ} (nn : 0 ≤ fee)
    (each : ∀ z ∈ U, ∃ P : Set X, IsOpen P ∧ z ∈ P ∧ ForcingJet N v P {z} f fee) :
    ForcingJet N v U U f fee := by
  have reg : ContDiffOn ℝ ∞ f U := by
    intro z hz
    obtain ⟨P,op,mem,jet⟩ := each z hz
    exact (jet.smooth.contDiffAt (op.mem_nhds mem)).contDiffWithinAt
  refine ⟨reg,reg.of_le (by simp),nn,?_⟩
  intro k hk z hz
  obtain ⟨P,_,_,jet⟩ := each z hz
  exact jet.budget.2.2 k hk z (mem_singleton _)

#print axioms registeredOwnerTransition
#print axioms registeredOwnerVelocityPrice
#print axioms registered_owner_velocity_at_sample
#print axioms registered_owner_velocity_window
#print axioms registered_owner_glue

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Coefficients.FlagStarRows.SmallPaths
variable {κ «ι» S : Type*} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- The velocity cost is summed within the chart of a single observation.
The neighborhood and the cost table may vary with the point. -/
def RegisteredVelocityAt {A : QuarticWeight n M} (pa : WeightCarrierTable A)
    (e : OpenPartialHomeomorph M X) (N : ℕ) (w : Pos) (z : X) (R : ForcingSeedRate)
    (h δ τ : ℝ) (grade : ℕ) : Prop :=
  ∃ (O : Set X) (a : Option (Fin A.count) → ℝ),
    IsOpen O ∧ z ∈ O ∧ FullVelocityJetTable pa e N w O {z} a ∧ R.Pays h δ τ grade (∑ i,a i)

/-- Bind the pointwise mass to the actual transported velocities.
The change of charts is charged once, independent of the number of modes. -/
theorem RegisteredVelocityAt.of_observations
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (phase : (ℕ ⊕ ℕ) → M → ℝ)
    (wave : (ℕ ⊕ ℕ) → ℝ) (W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (carry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
    (a : «ι») {N J : ℕ} (lower : N ≤ J) {v b : Pos} (fit : (v:ℝ) ≤ b) (small : (v:ℝ) ≤ 1)
    {rate : ForcingSeedRate} {τ : ℝ} {prior : ℕ} :
    let actual := site.withMaterialPhases phase wave
    let tab := WeightCarrierTable.integer W.weight W.label (actual.phase a) (actual.wavelength a)
    let tr := registeredOwnerVelocityPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N
    (∀ o, ∀ y ∈ site.obs o, actual.observedVelocityWindow W o J b rate τ prior y) →
    ∀ z ∈ (site.chart a).target, (site.chart a).symm z ∈ site.window a →
      RegisteredVelocityAt tab (site.chart a) N v z ((ForcingSeedRate.fixed tr).times rate)
        site.amplitude site.δ τ prior := by
  intro actual tab tr observed z target own
  obtain ⟨P,cost,op,hz,_,vel,mass⟩ := registered_owner_velocity_window
    (rate:=rate) (τ:=τ) (prior:=prior) site phase wave W carry a z target own lower fit small observed
  refine ⟨P,cost,op,hz,vel,?_⟩
  have shift := ForcingSeedRate.value_times (ForcingSeedRate.fixed tr) rate
    site.positive (show 0 < site.δ from Real.rpow_pos_of_pos site.positive _) τ 0 prior
  rw [Nat.zero_add] at shift
  refine ⟨Finset.sum_nonneg (fun i _ => (vel i).1.budget.2.1),mass.trans_eq ?_⟩
  rw [shift]
  simp only [ForcingSeedRate.value,ForcingSeedRate.fixed,NNReal.coe_zero,neg_zero,zero_mul,
    Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
  <;> rfl

#print axioms RegisteredVelocityAt.of_observations

private theorem registered_velocity_if_needed {A : QuarticWeight n M} {pa : WeightCarrierTable A}
    {e : OpenPartialHomeomorph M X} {N : ℕ} {w : Pos} {z : X} {R : ForcingSeedRate}
    {h δ τ : ℝ} {grade : ℕ} {need : Prop}
    (load : need → RegisteredVelocityAt pa e N w z R h δ τ grade) :
    ∃ (O : Set X) (a : Option (Fin A.count) → ℝ),
      IsOpen O ∧ z ∈ O ∧ ∀ V ⊆ O, need →
        FullVelocityJetTable pa e N w V {z} a ∧ R.Pays h δ τ grade (∑ i,a i) := by
  by_cases yes : need
  · obtain ⟨O,a,op,mem,vel,total⟩ := load yes
    refine ⟨O,a,op,mem,fun _ sub _ => ⟨fun i => ?_,total⟩⟩
    exact ⟨(vel i).1.restrict_domain sub,(vel i).2.restrict_domain sub⟩
  · exact ⟨univ,0,isOpen_univ,mem_univ _,fun _ _ h' => False.elim (yes h')⟩

/-- A single price for the actual masked pair of dual rows. Intersect
the observation neighborhoods at each point before applying the signed
Gram estimate. This avoids paying the cardinalities of the mode sets. -/
theorem registered_prepaid_owner_rows
    (j : S ≃ₗ[ℝ] SymmetricSquare X) {A B C : QuarticWeight n M}
    {pa : WeightCarrierTable A} {pb : WeightCarrierTable B} {pc : WeightCarrierTable C}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (e : OpenPartialHomeomorph M X) (m : κ →₀ ℤ) (i : Fin 3) (mask χ : X → ℝ)
    {N : ℕ} {w : Pos} (one : (w:ℝ) ≤ 1) {Ω : Set X} (op : IsOpen Ω) (target : Ω ⊆ e.target)
    {P : ℝ} (cutoff : ForcingJet N w Ω Ω mask P)
    (flat : ∀ y ∈ Ω, mask y ≠ 0 → χ y = 1)
    (cut R₁ R₂ R₃ : ForcingSeedRate) {h δ τ : ℝ} (hh : 0 < h) (small : h ≤ 1)
    (hδ : 0 < δ) (hτ : 0 ≤ τ) (maskPaid : cut.Pays h δ τ 0 P)
    (oneAt : ∀ z ∈ Ω, RegisteredVelocityAt pa e N w z R₁ h δ τ 0)
    (twoAt : 1 ≤ i.val → ∀ z ∈ Ω, RegisteredVelocityAt pb e N w z R₂ h δ τ 1)
    (threeAt : 2 ≤ i.val → ∀ z ∈ Ω, RegisteredVelocityAt pc e N w z R₃ h δ τ 2) :
    let T := quarticFoldedSourceRows j ka kb kc e e m i mask
    let R := foldedPhysicalSeedRate j N 1 cut R₁ R₂ R₃ i
    let seed := R.value h δ τ i.val
    0 ≤ seed ∧ ForcingJet N w Ω Ω T.1 seed ∧ ForcingJet N w Ω Ω T.2 seed ∧
      ∀ z ∈ Ω, χ z ≠ 1 → T.1 z = 0 ∧ T.2 z = 0 := by
  intro T R seed
  have nn : 0 ≤ seed := R.value_nonneg hh.le hδ.le τ i.val
  have each (z : X) (hz : z ∈ Ω) : ∃ V : Set X, IsOpen V ∧ z ∈ V ∧
      ForcingJet N w V {z} T.1 seed ∧ ForcingJet N w V {z} T.2 seed := by
    obtain ⟨U,a,ou,xu,first⟩ := registered_velocity_if_needed (need:=True) (fun _ => oneAt z hz)
    obtain ⟨V,b,ov,xv,second⟩ := registered_velocity_if_needed (fun h => twoAt h z hz)
    obtain ⟨W,c,ow,xw,third⟩ := registered_velocity_if_needed (fun h => threeAt h z hz)
    let D₁ := Ω ∩ (U ∩ (V ∩ W))
    have opened : IsOpen D₁ := op.inter (ou.inter (ov.inter ow))
    have inside : D₁ ⊆ Ω := inter_subset_left
    have mem : z ∈ D₁ := ⟨hz,xu,xv,xw⟩
    have sub : ({z} : Set X) ⊆ D₁ := singleton_subset_iff.mpr mem
    let path := (e : M → X) ∘ (e.symm : X → M)
    have same : EqOn path id D₁ := fun x hx => e.right_inv (target (inside hx))
    have maps : MapsTo path D₁ D₁ := fun x hx => by rw [same hx]; exact hx
    have img : path '' {z} = {z} := by rw [image_singleton,same mem]; rfl
    have tr (x : X) (hx : x ∈ ({z} : Set X)) (k : ℕ) (h₁ : 1 ≤ k) (_ : k ≤ N+1) :
        ‖iteratedFDeriv ℝ k path x‖ ≤ ((1:ℝ≥0):ℝ)^k := by
      have germ := same.eventuallyEq_of_mem (opened.mem_nhds (sub hx))
      rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds,NNReal.coe_one,one_pow]
      rcases eq_or_lt_of_le h₁ with rfl | hlt
      · rw [norm_iteratedFDeriv_one,fderiv_id]
        exact ContinuousLinearMap.norm_id_le
      · have df : fderiv ℝ (id : X → X) = fun _ ↦ ContinuousLinearMap.id ℝ X := funext fun _ ↦ fderiv_id
        rw [←show k-1+1 = k by omega,←norm_iteratedFDeriv_fderiv,df,
          iteratedFDeriv_const_of_ne (by omega : k-1 ≠ 0) _,Pi.zero_apply,norm_zero]
        exact zero_le_one
    have localCut : ForcingJet N w D₁ {z} mask P :=
      ⟨cutoff.smooth.mono inside,cutoff.budget.1.mono inside,maskPaid.nonneg,
        fun k hk y hy => cutoff.budget.2.2 k hk y (inside (sub hy))⟩
    have raw := quarticFoldedSourceRows_prepaid_seed j ka kb kc e e m i mask N w one D₁ D₁ {z} D₁
      opened opened sub a b c 1 P localCut (fun _ hy hy' => False.elim (hy' hy))
      cut R₁ R₂ R₃ hh small hδ hτ maskPaid (contDiffOn_id.congr same) maps tr
    have A₁ := first D₁ (fun _ hy => hy.2.1) trivial
    have B₁ := second D₁ (fun _ hy => hy.2.2.1)
    have C₁ := third D₁ (fun _ hy => hy.2.2.2)
    change path '' {z} = {z} at img
    dsimp only [path] at img
    rw [img] at raw
    obtain ⟨rows,paid⟩ := raw A₁.1 A₁.2 B₁ C₁
    exact ⟨D₁,opened,mem,
      ⟨rows.1,rows.1.of_le (by simp),nn,fun k hk y hy => (rows.2.2.2 k hk y hy).1.trans paid.bound⟩,
      ⟨rows.2.1,rows.2.1.of_le (by simp),nn,fun k hk y hy => (rows.2.2.2 k hk y hy).2.trans paid.bound⟩⟩
  refine ⟨nn,registered_owner_glue nn ?_,registered_owner_glue nn ?_,?_⟩
  · intro z hz
    obtain ⟨V,o,hv,jet,_⟩ := each z hz
    exact ⟨V,o,hv,jet⟩
  · intro z hz
    obtain ⟨V,o,hv,_,jet⟩ := each z hz
    exact ⟨V,o,hv,jet⟩
  · intro z hz no
    have van : mask z = 0 := Classical.byContradiction fun nz => no (flat z hz nz)
    simp [T,quarticFoldedSourceRows,van]

#print axioms registered_prepaid_owner_rows

#print axioms RegisteredVelocityAt

end CriticalEmbedding.Convergence
end
