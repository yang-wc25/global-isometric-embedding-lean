import CriticalEmbedding.NewBatch09.Normal.PhysicalChartSupport
import CriticalEmbedding.Foundations.Target
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-! Smooth physical placement of the same material increment when its
closed support stays inside the source chart on the physical manifold. -/

noncomputable section
open Set Function Filter Manifold IsManifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09
set_option autoImplicit false

/-- The source indicator gives a global smooth increment with the original
material representative throughout the true chart target. -/
theorem chartSourceIndicator_contMDiff_of_support_buffer
    {n : ℕ} {M V : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : OpenPartialHomeomorph M (E n)) (ha : a ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (N : E n → V) (hN : ContDiffOn ℝ ∞ N a.target)
    {Q : Set (E n)} (hsN : tsupport N ⊆ Q)
    (hbuffer : closure (a.symm '' Q) ⊆ a.source) :
    let Nphys := a.source.indicator (N ∘ (a : M → E n))
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,V) ∞ Nphys ∧
      tsupport Nphys ⊆ closure (a.symm '' Q) ∧
      tsupport Nphys ⊆ a.source ∧
      ∀ z ∈ a.target, N =ᶠ[𝓝 z] Nphys ∘ (a.symm : E n → M) := by
  intro Nphys
  obtain ⟨hsupp, _, _, hgerm⟩ := chartSourceIndicator_support_and_germs a N
  have hsub : support Nphys ⊆ a.symm '' Q := by
    rw [show support Nphys = a.symm '' (a.target ∩ support N) from hsupp]
    exact image_mono (fun _ hy => hsN (subset_closure hy.2))
  have hclosed : tsupport Nphys ⊆ closure (a.symm '' Q) := closure_mono hsub
  have hsource := hclosed.trans hbuffer
  refine ⟨?_, hclosed, hsource, hgerm⟩
  apply contMDiff_of_tsupport
  intro x hx
  have hxs := hsource hx
  have hNa := (hN.contDiffAt (a.open_target.mem_nhds (a.map_source hxs))).contMDiffAt
  apply (hNa.comp x (contMDiffAt_of_mem_maximalAtlas ha hxs)).congr_of_eventuallyEq
  filter_upwards [a.open_source.mem_nhds hxs] with y hy
  exact indicator_of_mem hy _

end CriticalEmbedding.NewBatch09
