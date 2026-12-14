import CriticalEmbedding.Convergence.PhysicalCarrierObservationWindows
import CriticalEmbedding.Convergence.Smoothing.CompactNativeTransitions

/-!
# A two-chart signed harmonic source

The owner chart is allowed to differ from the chart of the original
lattice cell. The velocity tables are read in the latter chart only.
A fixed transition price pays both arguments of the folded stress in
the owner coordinates, on the support of the original transported mask.
-/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {κ idx M : Type*} {n : ℕ} [DecidableEq κ]
  [Fintype idx] [DecidableEq idx] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M] [T2Space M]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Pos" => {t : ℝ // 0 < t}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The chart count, compact buffers and derivative order are fixed
before any center, scale, amplitude, stage failure or selected label. -/
def nativeHarmonicTransitionPrice (A : BufferedScalarAtlas idx n M)
    (window : idx → Set M) (closed : ∀ a, IsClosed (window a))
    (inside : ∀ a, window a ⊆ (A.chart a).source) (N : ℕ) : ℝ≥0 :=
  let cores := fun i ↦ A.observationBody i ∪ window i
  let compact := fun i ↦ (A.compact_observationBody i).union (closed i).isCompact
  let valid := fun i ↦ union_subset (A.observationBody_subset_source i) (inside i)
  let bill := compact_material_native_transition_price A.chart A.smoothChart cores compact valid (N+1)
  ⟨bill.choose,zero_le_one.trans bill.choose_spec.1⟩

def nativeHarmonicOwnerMask (L : Site) (owner : idx) (mask : M → ℝ) : X → ℝ :=
  (L.chart owner).target.indicator (mask ∘ ((L.chart owner).symm : X → M))

/-- A transported support point is observed by the original lattice
chart even when it is outside the owner's observation set. -/
theorem native_harmonic_owner_transition (L : Site) (N : ℕ)
    (o : idx → X) (mesh : Pos) (origin owner : idx) (index : Fin n → ℤ) :
    let e := L.chart owner
    let ob := L.chart origin
    let mask := physicalGridMask L.atlas L.center L.scale o mesh origin index
    let F := nativeHarmonicOwnerMask L owner mask
    let R := (ob : M → X) ∘ (e.symm : X → M)
    let T := nativeHarmonicTransitionPrice L.atlas L.window L.closed L.inside N
    tsupport mask ⊆ L.window owner →
    ∀ z ∈ tsupport F, z ∈ e.target ∧ e.symm z ∈ ob.source ∧ R z ∈ L.obs origin ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ (T:ℝ)^k := by
  classical
  intro e ob mask F R T placed
  have valid : tsupport mask ⊆ e.source := placed.trans (L.inside owner)
  have charged : tsupport F ⊆ e '' tsupport mask := by
    have closed := ((isClosed_tsupport mask).isCompact.image_of_continuousOn
      (e.continuousOn.mono valid)).isClosed
    refine closure_minimal ?_ closed
    intro y hy
    change e.target.indicator (mask ∘ (e.symm : X → M)) y ≠ 0 at hy
    have target : y ∈ e.target := by
      by_contra outside
      exact hy (Set.indicator_of_notMem outside _)
    rw [Set.indicator_of_mem target] at hy
    exact ⟨e.symm y,subset_tsupport mask hy,e.right_inv target⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := charged hz
  have member : ob x ∈ physicalGridSourceBody L.atlas L.center L.scale o mesh origin index :=
    ⟨x,hx,rfl⟩
  have obs : ob x ∈ L.obs origin :=
    (physicalGridSourceBody_spec L.atlas L.center L.scale o mesh origin index L.smallScale).2.1 member
  have src : x ∈ ob.source :=
    L.atlas.subordinate origin (physicalGridMask_tsupport L.atlas L.center L.scale o mesh origin index hx)
  have back : x ∈ L.atlas.observationBody origin := by
    have raw : ob x ∈ tsupport (nativeOuterCutoff (L.atlas.cutoff origin)
        (L.center origin) L.scale) := obs
    rw [nativeOuterCutoff_tsupport] at raw
    have hit : ob.symm (ob x) ∈ L.atlas.observationBody origin := ⟨_,raw,rfl⟩
    rwa [ob.left_inv src] at hit
  have here := valid hx
  refine ⟨e.map_source here,?_,?_,?_⟩
  · rwa [e.left_inv here]
  · change ob (e.symm (e x)) ∈ L.obs origin
    rwa [e.left_inv here]
  · let cores := fun a ↦ L.atlas.observationBody a ∪ L.window a
    let compact := fun a ↦ (L.atlas.compact_observationBody a).union (L.closed a).isCompact
    let inside := fun a ↦ union_subset (L.atlas.observationBody_subset_source a) (L.inside a)
    let bill := compact_material_native_transition_price L.atlas.chart L.atlas.smoothChart
      cores compact inside (N+1)
    have covers : e.symm (e x) ∈ cores origin ∩ cores owner := by
      rw [e.left_inv here]
      exact ⟨Or.inl back,Or.inr (placed hx)⟩
    intro k hk hK
    exact bill.choose_spec.2 origin owner (L.center origin) (L.center owner) L.scale
      L.smallScale k hk hK (e x) (e.map_source here) covers

#print axioms native_harmonic_owner_transition

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (L : MixedPhysicalSite κ idx n M) (origin owner : idx)
  (U V W : MixedPhysicalWeight κ n M) (stage : Fin 3) (N : ℕ)
  (mesh : {t : ℝ // 0 < t}) (primary second third : ForcingSeedRate) (τ : ℝ)

set_option quotPrecheck false
local notation "e" => (L.chart owner)
local notation "ob" => (L.chart origin)
local notation "φ" => (L.phase origin)
local notation "wave" => (L.wavelength origin)
local notation "R" => ((ob : M → X) ∘ ((e).symm : X → M))
local notation "rateₕ" => (nativeHarmonicTransitionPrice L.atlas L.window L.closed L.inside N)
local notation:max "rowsₕ" m:arg mask:arg =>
  quarticFoldedSourceRows j (U.carriers φ wave) (V.carriers φ wave) (W.carriers φ wave)
    e ob m stage mask
local notation:max "billₕ" C:arg =>
  foldedPhysicalSeedRate j N rateₕ (ForcingSeedRate.fixed C) primary second third stage

private theorem native_harmonic_chart_change :
    ContDiffOn ℝ ∞ R ((e).symm.trans ob).source := by
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart owner) (L.center owner) L.scale
  have hd : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart origin) (L.center origin) L.scale
  have regular := (𝓘(ℝ,X)).contDiffOn_extendCoordChange he hd
  rw [(𝓘(ℝ,X)).extendCoordChange_source,modelWithCornersSelf_coe,Set.image_id] at regular
  exact regular

/-- The three velocity tables may use different neighborhoods. Intersect
only the tables which actually enter this signed source. -/
private theorem native_harmonic_velocity_patch (z : X)
    (first : L.observedVelocityWindow U origin N mesh primary τ 0 z)
    (two : 1 ≤ stage.val → L.observedVelocityWindow V origin N mesh second τ 1 z)
    (three : 2 ≤ stage.val → L.observedVelocityWindow W origin N mesh third τ 2 z) :
    let tab := fun (Z : Weight) (T : Set X) (fees : Option (Fin Z.weight.count) → ℝ) ↦
      FullVelocityJetTable (WeightCarrierTable.integer Z.weight Z.label φ wave)
        ob N mesh T {z} fees
    ∃ O : Set X, ∃ (a : Option (Fin U.weight.count) → ℝ) (b : Option (Fin V.weight.count) → ℝ)
        (c : Option (Fin W.weight.count) → ℝ),
      IsOpen O ∧ z ∈ O ∧ tab U O a ∧ primary.Pays L.amplitude L.δ τ 0 (∑ l, a l) ∧
      (1 ≤ stage.val → tab V O b ∧ second.Pays L.amplitude L.δ τ 1 (∑ l, b l)) ∧
      (2 ≤ stage.val → tab W O c ∧ third.Pays L.amplitude L.δ τ 2 (∑ l, c l)) := by
  intro tab
  have elect (Z : Weight) (i : ℕ) (B : ForcingSeedRate)
      (read : i ≤ stage.val → L.observedVelocityWindow Z origin N mesh B τ i z) :
      ∃ O : Set X, ∃ fees : Option (Fin Z.weight.count) → ℝ, IsOpen O ∧ z ∈ O ∧
        (i ≤ stage.val → tab Z O fees ∧ B.Pays L.amplitude L.δ τ i (∑ l, fees l)) := by
    by_cases need : i ≤ stage.val
    · obtain ⟨O,fees,op,hit,_,table,paid⟩ := read need
      exact ⟨O,fees,op,hit,fun _ ↦ ⟨table,paid⟩⟩
    · exact ⟨univ,fun _ ↦ 0,isOpen_univ,mem_univ z,fun h ↦ (need h).elim⟩
  obtain ⟨O₁,a,op₁,hit₁,_,tab₁,cost₁⟩ := first
  obtain ⟨O₂,b,op₂,hit₂,pay₂⟩ := elect V 1 second two
  obtain ⟨O₃,c,op₃,hit₃,pay₃⟩ := elect W 2 third three
  refine ⟨O₁ ∩ (O₂ ∩ O₃),a,b,c,op₁.inter (op₂.inter op₃),⟨hit₁,hit₂,hit₃⟩,
    fullVelocityJetTable_restrict_domain tab₁ (fun _ h ↦ h.1),cost₁,?_,?_⟩
  · intro needed
    exact ⟨fullVelocityJetTable_restrict_domain (pay₂ needed).1 (fun _ h ↦ h.2.1),(pay₂ needed).2⟩
  · intro needed
    exact ⟨fullVelocityJetTable_restrict_domain (pay₃ needed).1 (fun _ h ↦ h.2.2),(pay₃ needed).2⟩

/-- Both stress components at a point use precisely the same transition
and the same original velocity fees, before the fixed positive envelope
is substituted. -/
private theorem native_harmonic_sample (m : κ →₀ ℤ) (mask : X → ℝ) (C : ℝ≥0)
    (small : (mesh:ℝ) ≤ 1) (hτ : 0 ≤ τ)
    (jet : ForcingJet N mesh univ univ mask C)
    (z : X) (target : z ∈ (e).target) (chart : (e).symm z ∈ (ob).source)
    (transition : ∀ k : ℕ, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ (rateₕ:ℝ)^k)
    (first : L.observedVelocityWindow U origin N mesh primary τ 0 (R z))
    (two : 1 ≤ stage.val → L.observedVelocityWindow V origin N mesh second τ 1 (R z))
    (three : 2 ≤ stage.val → L.observedVelocityWindow W origin N mesh third τ 2 (R z)) :
    let seed := (billₕ C).positiveRate.value L.amplitude L.δ τ stage.val
    ∃ P : Set X, IsOpen P ∧ z ∈ P ∧
      IntegerReturnInput P {z} (tsupport mask) (mesh:ℝ) N seed (rowsₕ m mask) := by
  intro seed
  obtain ⟨O,a,b,c,openO,inO,tab₁,cost₁,pay₂,pay₃⟩ :=
    native_harmonic_velocity_patch L origin U V W stage N mesh primary second third τ (R z)
      first two three
  let overlap := ((e).symm.trans ob).source
  have here : z ∈ overlap := ⟨target,chart⟩
  have regular := native_harmonic_chart_change L origin owner
  let P := overlap ∩ R ⁻¹' O
  have openP : IsOpen P :=
    regular.continuousOn.isOpen_inter_preimage ((e).symm.trans ob).open_source openO
  have hit : z ∈ P := ⟨here,inO⟩
  have sub : ({z} : Set X) ⊆ P := Set.singleton_subset_iff.mpr hit
  have localMask : ForcingJet N mesh P {z} mask C :=
    ⟨jet.smooth.mono (subset_univ _),jet.budget.1.mono (subset_univ _),jet.budget.2.1,
      fun k hk y _ ↦ jet.budget.2.2 k hk y (mem_univ y)⟩
  have off (y : X) (_ : y ∈ P) (outside : y ∉ tsupport mask) : mask y = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp outside).eq_of_nhds
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have bought := quarticFoldedSourceRows_prepaid_seed j (U.carriers φ wave)
    (V.carriers φ wave) (W.carriers φ wave) e ob m stage mask N mesh small
    O P {z} (tsupport mask) openO openP sub a b c rateₕ C localMask off
    (ForcingSeedRate.fixed C) primary second third L.positive L.small dp hτ
    (ForcingSeedRate.fixed_pays C.2 le_rfl)
    (regular.mono Set.inter_subset_left) (fun _ h ↦ h.2)
    (by intro y hy; obtain rfl := Set.mem_singleton_iff.mp hy; exact transition)
    (by rw [Set.image_singleton]; exact tab₁) cost₁
    (fun hi ↦ ⟨by rw [Set.image_singleton]; exact (pay₂ hi).1,(pay₂ hi).2⟩)
    (fun hi ↦ ⟨by rw [Set.image_singleton]; exact (pay₃ hi).1,(pay₃ hi).2⟩)
  have bound := bought.2.bound.trans
    ((billₕ C).positiveRate_spec (τ:=τ) L.positive dp stage.val).2
  have pair := bought.1
  refine ⟨P,openP,hit,pair.1,pair.2.1,pair.2.2.1,?_⟩
  intro k hk y hy
  have both := pair.2.2.2 k hk y hy
  exact ⟨both.1.trans bound,both.2.trans bound⟩

/-- At exterior samples both actual fields have a zero germ. This keeps
all samples of the original global mask, including the empty support
case, without requesting a velocity observation off its native chart. -/
private theorem native_harmonic_full_input
    {K : Set X} (closed : IsClosed K) (price : ℝ) (nonneg : 0 ≤ price)
    (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S))
    (inside : IntegerReturnInput univ K K (mesh:ℝ) N price T) :
    IntegerReturnInput univ univ K (mesh:ℝ) N price T := by
  refine ⟨inside.1,inside.2.1,inside.2.2.1,?_⟩
  intro k hk z _
  by_cases hit : z ∈ K
  · exact inside.2.2.2 k hk z hit
  have op := closed.isOpen_compl
  have sub : ({z} : Set X) ⊆ Kᶜ := Set.singleton_subset_iff.mpr hit
  have zero := ForcingJet.zero (V:=StrongDual ℝ S) (N:=N) (ell:=mesh) (U:=Kᶜ) (Z:={z})
  have first : ForcingJet N mesh Kᶜ {z} T.1 0 :=
    zero.congr op sub (fun y hy ↦ (inside.2.2.1 y (mem_univ y) hy).1)
  have second : ForcingJet N mesh Kᶜ {z} T.2 0 :=
    zero.congr op sub (fun y hy ↦ (inside.2.2.1 y (mem_univ y) hy).2)
  exact ⟨(first.budget.2.2 k hk z (mem_singleton z)).trans nonneg,
    (second.budget.2.2 k hk z (mem_singleton z)).trans nonneg⟩

/-- Price the actual ordered Gram rows with both orientations and both
Jacobian slots. Only the mask is expressed on the owner's chart. All
velocity observations are taken on the lattice chart, through its own
original observation set. This construction needs no mixed inverse. -/
theorem native_harmonic_owner_input
    (small : (mesh:ℝ) ≤ 1) (hτ : 0 ≤ τ)
    (o : idx → X) (index : Fin n → ℤ) (C : ℝ≥0) :
    let mask := physicalGridMask L.atlas L.center L.scale o mesh origin index
    let F := nativeHarmonicOwnerMask L owner mask
    let seed := (billₕ C).positiveRate.value L.amplitude L.δ τ stage.val
    tsupport mask ⊆ L.window owner →
    ForcingJet N mesh univ univ F C →
    (∀ z ∈ L.obs origin, L.observedVelocityWindow U origin N mesh primary τ 0 z) →
    (1 ≤ stage.val → ∀ z ∈ L.obs origin, L.observedVelocityWindow V origin N mesh second τ 1 z) →
    (2 ≤ stage.val → ∀ z ∈ L.obs origin, L.observedVelocityWindow W origin N mesh third τ 2 z) →
    0 < seed ∧ ∀ m : κ →₀ ℤ,
      IntegerReturnInput univ univ (tsupport F) (mesh:ℝ) N seed (rowsₕ m F) := by
  intro mask F seed placed jet first two three
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have pos : 0 < seed := ((billₕ C).positiveRate_spec (τ:=τ) L.positive dp stage.val).1
  have observation := native_harmonic_owner_transition L N o mesh origin owner index placed
  refine ⟨pos,?_⟩
  intro m
  apply native_harmonic_full_input (N:=N) (mesh:=mesh) (isClosed_tsupport F)
    seed pos.le (rowsₕ m F)
  apply integerReturnInput_of_singleton_windows (rowsₕ m F) univ (tsupport F)
    (tsupport F) isOpen_univ (isClosed_tsupport F) Subset.rfl
  · intro y _ out
    have vanish : F y = 0 := (notMem_tsupport_iff_eventuallyEq.mp out).eq_of_nhds
    simp only [quarticFoldedSourceRows,vanish,zero_smul,and_self]
  · intro z hz
    obtain ⟨target,chart,seen,transition⟩ := observation z hz
    exact native_harmonic_sample j L origin owner U V W stage N mesh primary second third τ
      m F C small hτ jet z target chart transition (first _ seen)
      (fun h ↦ two h _ seen) (fun h ↦ three h _ seen)

#print axioms native_harmonic_owner_input

end CriticalEmbedding.Convergence
end
