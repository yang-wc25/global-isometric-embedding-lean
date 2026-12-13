import CriticalEmbedding.Endpoint.MaterialNormalPosition

noncomputable section
open Set Function Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation
open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

variable {n q : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
local notation "X" => E n
local notation "Fc" => (F ∘ (e.symm : X → M))

/-- The shape slots distinguish frame coordinates wherever the chart is valid. -/
theorem NormalMeanChart.funded_frame_injective
    (N : NormalMeanChart S q F e σ) {z : X} (hz : z ∈ N.domain) :
    Function.Injective (N.frame z) := by
  intro a b eq
  apply N.entry_injective hz
  let col := fun (j : Fin q) (y : X) ↦ N.frame y (EuclideanSpace.single j 1)
  have forms : normalRowSynthesis σ Fc col z a = normalRowSynthesis σ Fc col z b := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    rw [RealizedNormalMean.synthesis_pair N z hz a u v,
      RealizedNormalMean.synthesis_pair N z hz b u v, N.shape z hz u v]
    simp only [real_inner_smul_right, (N.frame z).adjoint_inner_right, eq]
  exact congrArg (bilinearEntries n) forms

/-- At an immersed point of full codimension every normal vector is represented
in this room's own frame. -/
theorem NormalMeanChart.funded_frame_range
    (N : NormalMeanChart S q F e σ) {z : X} (hz : z ∈ N.domain)
    (dim : q + n = criticalDim n) (imm : Function.Injective (fderiv ℝ Fc z)) :
    (N.frame z).range = PolarGap.firstJetNormal (fderiv ℝ Fc z) := by
  let A := fderiv ℝ Fc z
  let K := PolarGap.firstJetNormal A
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨b, rfl⟩
    exact N.normal z hz b
  · have total := A.range.finrank_add_finrank_orthogonal
    change Module.finrank ℝ A.range + Module.finrank ℝ K =
      Module.finrank ℝ (E (criticalDim n)) at total
    rw [LinearMap.finrank_range_of_inj (f:=A.toLinearMap) imm] at total
    change Module.finrank ℝ K ≤ Module.finrank ℝ (N.frame z).range
    rw [LinearMap.finrank_range_of_inj (f:=(N.frame z).toLinearMap)
      (N.funded_frame_injective hz)]
    simp only [CriticalEmbedding.E, finrank_euclideanSpace_fin] at total ⊢
    omega

#print axioms NormalMeanChart.funded_frame_injective
#print axioms NormalMeanChart.funded_frame_range
end CriticalEmbedding.Endpoint
end
