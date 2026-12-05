import CriticalEmbedding.NewBatch09.Normal.PhysicalTensorSupport
import CriticalEmbedding.NewBatch09.Normal.PhysicalChartSupport
import CriticalEmbedding.NewBatch09.Normal.SupportedPhysicalResidual

/-! The material support makes the compensated physical change zero as a
germ throughout the part of the installation target outside the priced set. -/

noncomputable section
open Set Filter Bundle Manifold IsManifold
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.NewBatch09
open Convergence Convergence.Smoothing Installation
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "Form" => ChartForm D
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)

private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

/-- Extend the given price to the whole installation target using the
original residual and the same physical forcing in both tensor slots. -/
theorem chartSourceTensor_change_weightedJetBound_target
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (g : MetricM) (μ : ℝ) (Fphys : M → Y) (N : D → Y) (W : D → Form)
    {Q : Set D} (hsN : tsupport N ⊆ Q) (hsW : tsupport W ⊆ Q)
    (J : ℕ) (δ : {r : ℝ // 0 < r}) {L : ℝ} :
    let Nphys := a.source.indicator (N ∘ (a : M → D))
    let T : (x : M) → TangentForm D x := fun x =>
      if x ∈ a.source then maximalTensorReconstruct a W x else 0
    WeightedJetBound J δ Q (fun z =>
      chartHistoryTensor g μ (Fphys + μ • Nphys) a z -
        chartHistoryTensor g μ Fphys a z - W z) L →
      WeightedJetBound J δ a.target (fun z =>
        chartHistoryTensor g μ (Fphys + μ • Nphys) a z -
          chartHistoryTensor g μ Fphys a z -
          chartTensorField a (fun x => (T x).toLinearMap₁₂) z) L := by
  intro Nphys T hb
  let A := chartHistoryTensor g μ (Fphys + μ • Nphys) a
  let B := chartHistoryTensor g μ Fphys a
  let C := chartTensorField a (fun x => (T x).toLinearMap₁₂)
  have hC : EqOn C W a.target := (chartSourceTensor_support_and_coordinates a ha W).2.2.2
  refine ⟨hb.1, ?_⟩
  intro j hj z hz
  have hread := hC.eventuallyEq_of_mem (a.open_target.mem_nhds hz)
  change (δ : ℝ) ^ j * ‖iteratedFDeriv ℝ j (fun y => A y - B y - C y) z‖ ≤ L
  by_cases hzQ : z ∈ Q
  · have he : (fun y => A y - B y - C y) =ᶠ[𝓝 z] fun y => A y - B y - W y := by
      filter_upwards [hread] with y hy
      rw [hy]
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hb.2 j hj z hzQ
  · have hNzero : N =ᶠ[𝓝 z] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hzQ (hsN h))
    have hWzero : W =ᶠ[𝓝 z] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hzQ (hsW h))
    have hrep : N =ᶠ[𝓝 z] Nphys ∘ (a.symm : D → M) :=
      (chartSourceIndicator_support_and_germs a N).2.2.2 z hz
    have hxs := a.map_target hz
    have hat : Tendsto (a : M → D) (𝓝 (a.symm z)) (𝓝 z) := by
      simpa only [a.right_inv hz] using (a.continuousAt hxs).tendsto
    have hphys : Nphys =ᶠ[𝓝 (a.symm z)] 0 := by
      filter_upwards [a.open_source.mem_nhds hxs, (hrep.symm.trans hNzero).comp_tendsto hat]
        with y hy hNy
      have hval : Nphys (a.symm (a y)) = 0 := hNy
      simpa only [a.left_inv hy, Pi.zero_apply] using hval
    have hAB : A =ᶠ[𝓝 z] B := (chartHistoryTensor_update_jets_off_tsupport g μ
      Fphys Nphys a hz (notMem_tsupport_iff_eventuallyEq.mpr hphys)).2.1
    have he : (fun y => A y - B y - C y) =ᶠ[𝓝 z] (0 : D → Form) := by
      filter_upwards [hAB, hread.trans hWzero] with y hyAB hyC
      change A y - B y - C y = 0
      rw [hyAB, sub_self, show C y = 0 from hyC, sub_zero]
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    simpa only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero] using hb.1

end CriticalEmbedding.NewBatch09
