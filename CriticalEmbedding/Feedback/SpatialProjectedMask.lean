import CriticalEmbedding.Feedback.SpatialRoomPrincipal

/-! A global terminal seed must be supported even away from the
chart target. Extend the physical partition in the owner's chart
and keep its two folded rows on every genuine overlap. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

local notation "Letter" => (ℕ ⊕ ℕ)

variable {idx M Cut S : Type*} {n : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  [Fintype Cut]
  {L : MixedPhysicalSite Letter idx n M}
  {U V Z : MixedPhysicalWeight Letter n M} {i : Fin 3}
  (G : RegisteredGridSpectrum L U V Z i Cut)

/-- A receiver can have a different chart from the native grid.
Outside the receiver's target its representative is exactly zero. -/
def ownerMask (c : Cut) (owner : idx) : CriticalEmbedding.E n → ℝ :=
  let e := L.chart owner
  e.target.indicator ((G.partition c : M → ℝ) ∘ (e.symm : CriticalEmbedding.E n → M))

theorem ownerMask_geometry (c : Cut) (owner : idx) :
    let e := L.chart owner
    let raw := fun z ↦ G.partition c (e.symm z)
    let f := G.ownerMask c owner
    tsupport (G.partition c) ⊆ e.source →
    tsupport f = e '' tsupport (G.partition c) ∧
    HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
    ∀ z ∈ e.target, f =ᶠ[𝓝 z] raw := by
  intro e raw f inside
  have compact : IsCompact (e '' tsupport (G.partition c)) :=
    (isClosed_tsupport _).isCompact.image_of_continuousOn (e.continuousOn.mono inside)
  have onChart (z) (hz : z ∈ e.target) : f =ᶠ[𝓝 z] raw := by
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    exact Set.indicator_of_mem hy raw
  have carried : tsupport f ⊆ e '' tsupport (G.partition c) := by
    refine closure_minimal ?_ compact.isClosed
    intro z hz
    change f z ≠ 0 at hz
    by_cases here : z ∈ e.target
    · have hit : G.partition c (e.symm z) ≠ 0 := fun eq ↦ hz ((onChart z here).eq_of_nhds.trans eq)
      exact ⟨e.symm z,subset_tsupport (G.partition c : M → ℝ) hit,e.right_inv here⟩
    · exact (hz (Set.indicator_of_notMem here raw)).elim
  have support : tsupport f = e '' tsupport (G.partition c) := by
    apply Set.Subset.antisymm carried
    rintro _ ⟨p,hp,rfl⟩
    have home := inside hp
    by_contra miss
    have cont := e.continuousAt home
    have dead := (notMem_tsupport_iff_eventuallyEq.mp miss).comp_tendsto cont
    have live := (onChart (e p) (e.map_source home)).comp_tendsto cont
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hp
    filter_upwards [dead,live,e.open_source.mem_nhds home] with y zero eq hy
    change f (e y) = 0 at zero
    change f (e y) = G.partition c (e.symm (e y)) at eq
    rw [e.left_inv hy] at eq
    exact eq.symm.trans zero
  refine ⟨support,show IsCompact (tsupport f) by rw [support]; exact compact,
    contDiff_iff_contDiffAt.mpr (fun z ↦ ?_),onChart⟩
  by_cases hit : z ∈ tsupport f
  · have target : z ∈ e.target := by
      obtain ⟨x,hx,rfl⟩ := carried hit
      exact e.map_source (inside hx)
    have atlas : e ∈ maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ M :=
      nativeChart_mem_maximalAtlas (L.atlas.smoothChart owner) (L.center owner) L.scale
    have smooth := ((G.partition c).contMDiff.contMDiffAt.comp z
      (contMDiffAt_symm_of_mem_maximalAtlas atlas target)).contDiffAt
    exact smooth.congr_of_eventuallyEq (onChart z target)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hit)

variable [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

/-- The mask for injection has a plateau at every visit, including
the boundary of the actual partition.  The globally supported pair
has the original germ at every chart point, with no restrictions
on the phases outside the chart. -/
theorem owner_masked_pair (c : Cut) (owner : idx) (row : Letter →₀ ℤ)
    (gate : ℕ → CriticalEmbedding.E n → ℝ) :
    let e := L.chart owner
    let raw := fun z ↦ G.partition c (e.symm z)
    let f := G.ownerMask c owner
    let k := fun (w : MixedPhysicalWeight Letter n M) ↦ w.carriers (L.phase owner) (L.wavelength owner)
    let pair := fun mask ↦ quarticFoldedSourceRows j (k U) (k V) (k Z) e e row i mask
    tsupport (G.partition c) ⊆ e.source →
    (∀ z ∈ e.target, e.symm z ∈ tsupport (G.partition c) → gate 0 z = 1) →
    (∀ m, ∀ z ∈ tsupport (gate m), gate (m+1) z = 1) →
    (∀ m, ∀ z ∈ tsupport f, gate m z = 1) ∧
    (∀ z, f z = 0 → (pair f).1 z = 0 ∧ (pair f).2 z = 0) ∧
    ∀ z ∈ e.target, (pair f).1 =ᶠ[𝓝 z] (pair raw).1 ∧ (pair f).2 =ᶠ[𝓝 z] (pair raw).2 := by
  intro e raw f k pair inside first nested
  obtain ⟨same,_,_,localEq⟩ := G.ownerMask_geometry c owner inside
  have flat (m : ℕ) (z) (hz : z ∈ tsupport f) : gate m z = 1 := by
    induction m with
    | zero =>
      rw [same] at hz
      obtain ⟨x,hx,rfl⟩ := hz
      exact first _ (e.map_source (inside hx)) (by rw [e.left_inv (inside hx)]; exact hx)
    | succ m ih => exact nested m z (subset_tsupport (gate m) (ih.trans_ne one_ne_zero))
  refine ⟨flat,fun z zero ↦ ?_,?_⟩
  · simp [pair,quarticFoldedSourceRows,zero]
  intro z hz
  constructor <;> filter_upwards [localEq z hz] with y eq <;>
    simp only [pair,quarticFoldedSourceRows,show f y = raw y from eq]

#print axioms ownerMask_geometry
#print axioms owner_masked_pair

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
end
