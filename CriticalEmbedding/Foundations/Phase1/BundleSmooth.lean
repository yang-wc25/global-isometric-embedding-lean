import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import GlobalEmbedding.Paper.ManifoldFiniteOperatorSmoothness

/-! # Smooth scalar tests in actual vector-bundle charts -/

noncomputable section

open Bundle Manifold Set Filter
open scoped ContDiff Topology
open GlobalEmbedding.Paper

namespace CriticalEmbedding.Phase1

section BilinearBundle

variable {EB HB B V : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : B → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  [∀ x, TopologicalSpace (F x)] [TopologicalSpace (TotalSpace V F)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)]
  [FiberBundle V F] [VectorBundle ℝ V F]

/-- Smooth scalar evaluations in one actual local frame imply smoothness of
the complete bilinear-form section, with the original bundle topology. -/
theorem contMDiffAt_bilinear_bundle_of_chart_evaluations {k : ℕ∞ω}
    (b : (x : B) → F x →L[ℝ] F x →L[ℝ] ℝ) (x₀ : B)
    (h : ∀ v w : V, ContMDiffAt IB 𝓘(ℝ) k
      (fun x => b x ((trivializationAt V F x₀).symm x v)
        ((trivializationAt V F x₀).symm x w)) x₀) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) k
      (fun x => TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ) x (b x)) x₀ := by
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply (manifold_finite_operator_smooth_iff _ x₀).mpr
  intro v
  apply (manifold_finite_operator_smooth_iff _ x₀).mpr
  intro w
  apply (h v w).congr_of_eventuallyEq
  filter_upwards [(trivializationAt V F x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt V F x₀)] with x hx
  simpa using (inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : B => ℝ) (ϕ := b x) hx hx
    (Set.mem_univ x))

/-- A constant vector in any smooth bundle chart gives a local smooth section. -/
theorem contMDiffAt_inverse_frame_vector {k : ℕ∞ω}
    [ContMDiffVectorBundle k V F IB]
    (e : Trivialization V (TotalSpace.proj : TotalSpace V F → B))
    [MemTrivializationAtlas e] {x : B} (hx : x ∈ e.baseSet) (v : V) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, V)) k
      (fun y => TotalSpace.mk' V y (e.symmL ℝ y v)) x := by
  apply (e.contMDiffAt_section_iff hx).mpr
  apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  rw [e.symmL_apply hy, e.apply_mk_symm hy]

end BilinearBundle

end CriticalEmbedding.Phase1
