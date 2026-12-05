import CriticalEmbedding.NewBatch09.Normal.PhysicalResidualGerms

/-! Outside the actual physical closed support, the complete original
residual and all its coordinate jets are unchanged by the same update. -/

noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09
open Installation Convergence Convergence.Smoothing
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)

/-- The same physical update has the same full residual germ and every
tensor jet at an observation point outside the increment's closed support. -/
theorem chartHistoryTensor_update_jets_off_tsupport
    (g : MetricM) (μ : ℝ) (F N : M → Y) (a : OpenPartialHomeomorph M D)
    {z : D} (hz : z ∈ a.target) (hx : a.symm z ∉ tsupport N) :
    (∀ᶠ y in 𝓝 (a.symm z), originalResidual g (F + μ • N) y =
      originalResidual g F y) ∧
    (chartHistoryTensor g μ (F + μ • N) a =ᶠ[𝓝 z] chartHistoryTensor g μ F a) ∧
    ∀ k : ℕ, iteratedFDeriv ℝ k (chartHistoryTensor g μ (F + μ • N) a) z =
      iteratedFDeriv ℝ k (chartHistoryTensor g μ F a) z := by
  have hzero : N =ᶠ[𝓝 (a.symm z)] (fun _ => 0) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hupdate : F + μ • N =ᶠ[𝓝 (a.symm z)] F := by
    filter_upwards [hzero] with y hy
    change F y + μ • N y = F y
    rw [hy, smul_zero, add_zero]
  have hphysical := originalResidual_eventuallyEq_of_physical_germ g (F + μ • N) F hupdate
  have hchart := chartHistoryTensor_eventuallyEq_of_physical_germ g μ (F + μ • N) F a hz hupdate
  exact ⟨hphysical, hchart, fun k => (hchart.iteratedFDeriv ℝ k).eq_of_nhds⟩

end CriticalEmbedding.NewBatch09
