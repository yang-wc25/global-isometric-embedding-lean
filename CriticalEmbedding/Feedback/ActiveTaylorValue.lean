import CriticalEmbedding.Convergence.ManifoldScalarSmoothing
import CriticalEmbedding.Convergence.MetricHistory
import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorApproximation

/-!
# Read a Taylor value in a chart active at the same point

A Taylor window can extend beyond the support of its own partition
weight. The atlas pays for both slots of the transition to an active
chart before the origins, scale, section or observation point are given.
The history estimate keeps the prescribed metric and the actual map.
-/

noncomputable section
open Manifold Bundle Set GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence.Smoothing.BufferedScalarAtlas
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Installation

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance activeFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance activeFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [Fintype idx] (ag : BufferedScalarAtlas idx n M)

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Pos" => {x : ℝ // 0 < x}

/-- First derivative price of the atlas, common to all active transitions. -/
def activeTaylorPrice : ℝ :=
  (ag.exists_native_observation_prices 1).choose_spec.choose

theorem one_le_activeTaylorPrice : 1 ≤ ag.activeTaylorPrice :=
  (ag.exists_native_observation_prices 1).choose_spec.choose_spec.2.1

variable [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

/-- Both slots of an arbitrary section are pulled back by the same
derivative. This holds for every active index at the observed point. -/
theorem active_tensor_value_le
    (c : idx → X) (s : Pos) (hs : (s:ℝ) ≤ 1) (i : idx) (z : X)
    (hit : z ∈ tsupport (ag.nativeCutoffs c s i))
    (j : idx) (active : (ag.nativeCharts c s i).symm z ∈ tsupport (ag.part j))
    (S : TensorSection (I := IM) (M := M)) :
    ‖chartTensorField (ag.nativeCharts c s i) S z‖ ≤
      ‖chartTensorField (ag.nativeCharts c s j) S
        (ag.nativeCharts c s j ((ag.nativeCharts c s i).symm z))‖ * ag.activeTaylorPrice ^ 2 := by
  classical
  let J := fderiv ℝ ((ag.nativeCharts c s j) ∘ (ag.nativeCharts c s i).symm) z
  have target := nativeOuterCutoff_support_in_chart (ag.supportCutoff i) (c i) s hit
  have source : (ag.nativeCharts c s i).symm z ∈ (ag.nativeCharts c s j).source :=
    ag.subordinate j active
  have cost : ‖J‖ ≤ ag.activeTaylorPrice := by
    have prices := (ag.exists_native_observation_prices 1).choose_spec.choose_spec.2.2
      c s hs i z hit j ((ag.part.mem_fintsupport_iff _ j).mpr active)
    simpa only [J,activeTaylorPrice,norm_iteratedFDeriv_one,pow_one] using prices.2 1 le_rfl le_rfl
  have same := maximalTensorCoordinates_transition
    (nativeChart_mem_maximalAtlas (ag.smoothChart j) (c j) s)
    (nativeChart_mem_maximalAtlas (ag.smoothChart i) (c i) s)
    (continuousTensorSection S) target source
  simp only [chartTensorField_eq_maximalCoordinates]
  rw [same]
  exact (norm_bilinearComp_same_le _ J).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg J) cost 2) (norm_nonneg _))

/-- The active chart has a positive partition weight and a full ball
of observations around this very point. It works for every history
tensor, so the chart choice does not depend on a replacement map. -/
theorem exists_active_history_value
    (c : idx → X) (s : Pos) (hs : (s:ℝ) ≤ 1) (i : idx) (z : X)
    (inside : z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius) :
    let x := (ag.nativeCharts c s i).symm z
    ∃ j, 0 < ag.part j x ∧ x ∈ (ag.nativeCharts c s j).source ∧
      (ag.nativeCharts c s j).symm (ag.nativeCharts c s j x) = x ∧
      Metric.ball (ag.nativeCharts c s j x) ag.radius ⊆
        atlasTaylorWindow ag.part (ag.nativeCharts c s) j ag.radius ∧
      Metric.ball (ag.nativeCharts c s j x) ag.radius ⊆ tsupport (ag.nativeCutoffs c s j) ∧
      ∀ (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
        (σ : ℝ) (F : M → CriticalEmbedding.E (criticalDim n)) (B : ℝ),
        B < ‖chartHistoryTensor g σ F (ag.nativeCharts c s i) z‖ →
        B / ag.activeTaylorPrice ^ 2 <
          ‖chartHistoryTensor g σ F (ag.nativeCharts c s j) (ag.nativeCharts c s j x)‖ := by
  intro x
  obtain ⟨j,pos⟩ := ag.part.exists_pos_of_mem (mem_univ x)
  have active : x ∈ tsupport (ag.part j) := subset_tsupport (ag.part j) pos.ne'
  have source : x ∈ (ag.nativeCharts c s j).source := ag.subordinate j active
  have ball : Metric.ball (ag.nativeCharts c s j x) ag.radius ⊆
      atlasTaylorWindow ag.part (ag.nativeCharts c s) j ag.radius := by
    have radius : 2 * (ag.radius/2) = ag.radius := by ring
    simpa only [radius] using
      ag.ball_subset_native_window c s j active (b := ag.radius/2) radius.le
  refine ⟨j,pos,source,(ag.nativeCharts c s j).left_inv source,ball,
    fun _ h ↦ ag.native_window_subset_cutoff c s hs j (subset_closure (ball h)),?_⟩
  intro g σ F B heavy
  have hit := ag.native_window_subset_cutoff c s hs i (subset_closure inside)
  have bound := ag.active_tensor_value_le c s hs i z hit j active (originalResidual g F)
  apply (div_lt_iff₀ (pow_pos (zero_lt_one.trans_le ag.one_le_activeTaylorPrice) 2)).mpr
  apply heavy.trans_le
  simp only [chartHistoryTensor,Pi.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left bound (norm_nonneg _)

#print axioms activeTaylorPrice
#print axioms one_le_activeTaylorPrice
#print axioms active_tensor_value_le
#print axioms exists_active_history_value

end CriticalEmbedding.Convergence.Smoothing.BufferedScalarAtlas
end
