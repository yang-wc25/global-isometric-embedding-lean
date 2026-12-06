import CriticalEmbedding.NewBatch09.Normal.PhysicalOverlapBudget
import CriticalEmbedding.NewBatch09.Normal.PhysicalErrorReadout

/-! Observe a tensor with fixed physical support throughout a compact
observer window using the chart transition only over that support. -/

noncomputable section
open Set Filter Manifold IsManifold
open scoped ContDiff Topology
namespace CriticalEmbedding.NewBatch09
open Installation Convergence.Smoothing Correction.Phase1
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "D" => E n
local notation "IM" => 𝓘(ℝ,D)
local notation "SectionM" => TensorSection (I := IM) (M := M)

private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup (ChartForm D) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ (ChartForm D) := inferInstance

/-- One constant chosen from the support buffer, the two charts and the
observation order works for all supported tensors, widths and source prices. -/
theorem exists_chartTensorField_supported_observer_weightedJetBound
    (a d : OpenPartialHomeomorph M D)
    (ha : a ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M)
    (Kphys : Set M) (hK : IsClosed Kphys) (hKa : Kphys ⊆ a.source)
    (B : Set D) (hB : IsCompact B) (hBd : B ⊆ d.target) (J : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : SectionM),
      ContDiffOn ℝ ∞ (chartTensorField a R) a.target →
      closure {x : M | R x ≠ 0} ⊆ Kphys →
      ∀ (δ : {r : ℝ // 0 < r}), (δ : ℝ) ≤ 1 → ∀ L : ℝ,
        WeightedJetBound J δ a.target (chartTensorField a R) L →
        WeightedJetBound J δ B (chartTensorField d R) (C * L) := by
  let Kobs := B ∩ d.symm ⁻¹' Kphys
  have hclosed : IsClosed Kobs :=
    (d.continuousOn_symm.mono hBd).preimage_isClosed_of_isClosed hB.isClosed hK
  have hcompact : IsCompact Kobs := hB.of_isClosed_subset hclosed inter_subset_left
  have hover : Kobs ⊆ d.target ∩ d.symm ⁻¹' a.source :=
    fun _ hz => ⟨hBd hz.1, hKa hz.2⟩
  obtain ⟨C, hC, hprice⟩ := exists_chartTensorField_overlap_weightedJetBound
    a d ha hd Kobs hcompact hover J
  refine ⟨C, hC, ?_⟩
  intro R hR hcarrier δ hδ L hsource
  have hlocal := hprice R hR δ hδ L hsource
  refine ⟨hlocal.1, ?_⟩
  intro j hj z hz
  by_cases hx : d.symm z ∈ Kphys
  · exact hlocal.2 j hj z ⟨hz, hx⟩
  · have hgerm := chartTensorField_eventuallyEq_zero_off_carrier R d (hBd hz)
        (fun h => hx (hcarrier h))
    have hjet : iteratedFDeriv ℝ j (chartTensorField d R) z = 0 := by
      simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using
        (hgerm.iteratedFDeriv ℝ j).eq_of_nhds
    rw [hjet, norm_zero, mul_zero]
    exact hlocal.1

end CriticalEmbedding.NewBatch09
