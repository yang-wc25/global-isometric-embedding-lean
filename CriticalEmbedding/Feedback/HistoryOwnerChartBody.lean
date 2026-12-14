import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly

/-! Compact source bodies belong to the actual solving chart.

An unrestricted inverse image under a partial chart need not be compact.
Use the image of the original closed physical support, and extend its
chart representative by zero only outside the genuine chart target.
-/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
open Smoothing Endpoint Installation Correction.Phase1
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)

/-- The compact body is an image of the actual physical support. -/
def historyChartBody (e : OpenPartialHomeomorph M X) (f : M → ℝ) : Set X :=
  e '' tsupport f

theorem history_chart_body (e : OpenPartialHomeomorph M X) (f : M → ℝ)
    (Ω : Set X) (target : Ω ⊆ e.target) (carried : tsupport f ⊆ e.symm '' Ω) :
    IsCompact (historyChartBody e f) ∧ historyChartBody e f ⊆ Ω ∧
      ∀ y ∈ Ω, y ∉ historyChartBody e f → (f ∘ (e.symm : X → M)) y = 0 := by
  have src : tsupport f ⊆ e.source := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := carried hx
    exact e.map_target (target hz)
  have compact : IsCompact (historyChartBody e f) :=
    (isClosed_tsupport f).isCompact.image_of_continuousOn (e.continuousOn.mono src)
  have inside : historyChartBody e f ⊆ Ω := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := carried hx
    rw [e.right_inv (target hz)]
    exact hz
  refine ⟨compact,inside,?_⟩
  intro y hy outside
  by_contra nonzero
  exact outside ⟨e.symm y,subset_tsupport f nonzero,e.right_inv (target hy)⟩

/-- Zero extension of the same physical function in one actual chart. -/
def historyChartExtension (e : OpenPartialHomeomorph M X) (f : M → ℝ) : X → ℝ :=
  e.target.indicator (f ∘ (e.symm : X → M))

/-- The extension has the original germ at every genuine chart point,
is smooth globally, and has compact support in the prescribed open room. -/
theorem history_chart_extension (e : OpenPartialHomeomorph M X)
    (maximal : e ∈ maximalAtlas IM ∞ M) (f : M → ℝ)
    (smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ f)
    (Ω : Set X) (target : Ω ⊆ e.target) (carried : tsupport f ⊆ e.symm '' Ω) :
    let χ := historyChartExtension e f
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      ∀ z ∈ e.target, χ =ᶠ[𝓝 z] f ∘ (e.symm : X → M) := by
  intro χ
  obtain ⟨compact,inside,_⟩ := history_chart_body e f Ω target carried
  have germ (z : X) (hz : z ∈ e.target) : χ =ᶠ[𝓝 z] f ∘ (e.symm : X → M) := by
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    exact Set.indicator_of_mem hy _
  have sub : tsupport χ ⊆ historyChartBody e f := by
    apply closure_minimal _ compact.isClosed
    intro z hz
    by_cases hit : z ∈ e.target
    · refine ⟨e.symm z,subset_tsupport f ?_,e.right_inv hit⟩
      change χ z ≠ 0 at hz
      simpa only [χ,historyChartExtension,Set.indicator_of_mem hit,Function.comp_apply] using hz
    · exact (hz (Set.indicator_of_notMem hit _)).elim
  refine ⟨contDiff_iff_contDiffAt.mpr (fun z => ?_),
    compact.of_isClosed_subset (isClosed_tsupport χ) sub,sub.trans inside,germ⟩
  by_cases live : z ∈ tsupport χ
  · have hit : z ∈ e.target := target (inside (sub live))
    have reg := (smooth.contMDiffAt.comp z
      (contMDiffAt_symm_of_mem_maximalAtlas maximal hit)).contDiffAt
    exact reg.congr_of_eventuallyEq (germ z hit)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp live)

section Grid
variable {κ idx Cut : Type*} [DecidableEq κ] [Fintype Cut]
  {site : MixedPhysicalSite κ idx n M} {U V W : MixedPhysicalWeight κ n M} {i : Fin 3}
  (G : RegisteredGridSpectrum site U V W i Cut)

def RegisteredGridSpectrum.historyOwnerBody (owner : idx) (a : Fin G.count) : Set X :=
  historyChartBody (site.chart owner) (G.partition (mixedGridCell G.labels a))

/-- The retained source uses its own closed partition support; neither
the owner nor the original counting cell is reselected. -/
theorem RegisteredGridSpectrum.history_owner_body (owner : idx) (a : Fin G.count)
    (Ω : Set X) (target : Ω ⊆ (site.chart owner).target)
    (carried : tsupport (G.partition (mixedGridCell G.labels a)) ⊆
      (site.chart owner).symm '' Ω) :
    IsCompact (G.historyOwnerBody owner a) ∧ G.historyOwnerBody owner a ⊆ Ω ∧
      ∀ y ∈ Ω, y ∉ G.historyOwnerBody owner a →
        G.partition (mixedGridCell G.labels a) ((site.chart owner).symm y) = 0 :=
  history_chart_body (site.chart owner) (G.partition (mixedGridCell G.labels a)) Ω target carried

end Grid
end CriticalEmbedding.Convergence
