import CriticalEmbedding.NewBatch09.Transfer.FiniteMaterialCharts
import CriticalEmbedding.Endpoint.NativeSeriesEndpoint
import GlobalEmbedding.Offline.FiniteBlockSchedule

/-!
# Block entrance budgets for outgoing physical residuals

At operation `j`, the amplitude is at most its value at the entrance of
the current block. An estimate on the outgoing state `F (j+1)` can therefore
use a different coefficient in every block. The finite material charts are
fixed for the sequence, while the chart reporting a bound can vary with
both the operation and the observed point.
-/

noncomputable section
set_option autoImplicit false

open Filter Manifold Bundle GlobalEmbedding.Offline
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch09

/-- The full interval and the paid coefficient concern the block containing
the operation, including its left endpoint and excluding its right endpoint. -/
theorem blockEntry_residualPower_bound (h : ℕ → ℝ)
    (hpos0 : 0 < h 0) (hsmall : h 0 < 1)
    (hnext : ∀ j, h (j+1) = (h j) ^ (65/32 : ℝ))
    (entry : ℕ → ℕ) (e0 : entry 0 = 0) (he : StrictMono entry)
    (K : ℕ → ℝ) (hK0 : 0 ≤ K) (δ : ℝ) (hδ : 0 ≤ δ)
    (hentry : ∀ r, K r * (h (entry r)) ^ δ ≤ 1) (j : ℕ) :
    let r := stageIndex entry j
    entry r ≤ j ∧ j < entry (r+1) ∧ K r * (h j) ^ δ ≤ 1 := by
  let r := stageIndex entry j
  have hl : entry r ≤ j := stageIndex_entered entry e0 j
  obtain ⟨hclosed, hpos, _⟩ :=
    Endpoint.amplitude_of_power_recurrence h (65/32) (by norm_num) hpos0 hsmall hnext
  have hmono : h j ≤ h (entry r) := by
    rw [hclosed j, hclosed (entry r)]
    exact Real.rpow_le_rpow_of_exponent_ge hpos0 hsmall.le
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 65/32) hl)
  refine ⟨hl, stageIndex_before_next entry he j, ?_⟩
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hpos j).le hmono hδ) (hK0 r)).trans
    (hentry r)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {ι : Type*} [Fintype ι]
local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (criticalDim n)

/-- Bounds for the entire outgoing physical tensor on a fixed finite family
of material charts give the original endpoint's fixed-chart bounds. The
entry budget absorbs the varying block coefficient at each operation.
The input tensor uses the prescribed metric and the actual successor map. -/
theorem fixedChartResidualBounds_of_material_block_estimates
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F : ℕ → M → V) (μ : ℝ) (h : ℕ → ℝ) (hpos0 : 0 < h 0) (hsmall : h 0 < 1)
    (hnext : ∀ j, h (j+1) = (h j) ^ (65/32 : ℝ))
    (entry : ℕ → ℕ) (e0 : entry 0 = 0) (hstrict : StrictMono entry)
    (K : ℕ → ℝ) (hK0 : 0 ≤ K) (hentry : ∀ r, K r * (h (entry r)) ^ (1/64 : ℝ) ≤ 1)
    (e : ι → OpenPartialHomeomorph M (E n)) (he : ∀ i, e i ∈ IsManifold.maximalAtlas IM ∞ M)
    (hout : ∀ x : M, ∀ᶠ j in atTop, ∃ i : ι, x ∈ (e i).source ∧
      ‖Convergence.Smoothing.chartTensorField (e i)
        (fun p ↦ (μ^2)⁻¹ • Installation.originalResidual g (F (j+1)) p) (e i x)‖ ≤
        K (stageIndex entry j) * (h j) ^ (65/32 + 1/64 : ℝ)) :
    Endpoint.FixedChartResidualBounds g F μ h := by
  have hpos := (Endpoint.amplitude_of_power_recurrence h (65/32) (by norm_num)
    hpos0 hsmall hnext).2.1
  apply Endpoint.fixedChartResidualBounds_of_outgoing_estimates g F μ h hpos hnext
  intro x
  refine ⟨chartAt (E n) x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source (E n) x, ?_⟩
  intro k l
  let P := materialChartTensorPrice e x
  have hP : 0 ≤ P := materialChartTensorPrice_nonneg e x
  refine ⟨P, ?_⟩
  filter_upwards [hout x] with j hj
  obtain ⟨i, hi, hraw⟩ := hj
  have hc := chartBilinCoefficient_le_material e he
    (fun p ↦ (μ^2)⁻¹ • Installation.originalResidual g (F (j+1)) p) x i hi k l
  have hpaid := (blockEntry_residualPower_bound h hpos0 hsmall hnext entry e0 hstrict
    K hK0 (1/64) (by norm_num) hentry j).2.2
  refine ⟨K (stageIndex entry j) * P, ?_, ?_⟩
  · exact (hc.trans (mul_le_mul_of_nonneg_right hraw hP)).trans_eq (by ring)
  · calc
      (K (stageIndex entry j) * P) * (h j) ^ (1/64 : ℝ) =
          (K (stageIndex entry j) * (h j) ^ (1/64 : ℝ)) * P := by ring
      _ ≤ 1 * P := mul_le_mul_of_nonneg_right hpaid hP
      _ = P := one_mul P

end CriticalEmbedding.NewBatch09
