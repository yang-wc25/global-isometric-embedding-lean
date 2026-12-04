import CriticalEmbedding.Endpoint.ScheduledSeries
import CriticalEmbedding.Endpoint.NativeSeriesEndpoint
import CriticalEmbedding.Endpoint.ChartBudgetClass

/-!
# Scheduled physical operations with native residuals and physical budgets

The scheduler's state and entrance indices determine every map and displacement
in this theorem. The same displacements provide the chart jets, derivative and
value costs, and the exact original-metric residual (TeX 3636–3715). The cost
structure can be produced from the previously priced chart class. It contains
only actual operation estimates, no limit-map conclusions.
-/

noncomputable section

open Filter Manifold Bundle Topology GlobalEmbedding.Offline
open scoped ContDiff NNReal ENNReal

namespace CriticalEmbedding.Endpoint

universe u v

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

/-- The same scheduled history reaches all four endpoint conclusions from
actual fixed-chart residuals and summable ambient costs. Its global injection
is proved from the derivative and value costs of those very operations. -/
theorem scheduled_embedding_of_chart_residuals_and_budgets {S : Type v}
    (g auxiliary : Reference.Draft.Metric n M)
    (entry : ℕ → ℕ) (he : StrictMono entry) (hz : entry 0 = 0) (state : ℕ → S)
    (position : S → M → V) (move : ℕ → S → S → M → V)
    (hstep : ∀ j x, position (state (j + 1)) x = position (state j) x +
      move (stageIndex entry j) (state j) (state (j + 1)) x)
    (hF0 : ContMDiff IM IV ∞ (position (state 0)))
    (h C quota : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 < 1)
    (hnext : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ))
    (hC : ∀ r, 0 ≤ C r) (hquota : Summable quota)
    (quotaAtEntry : ∀ r, C r * h (entry r) ^ (1 / 3 : ℝ) /
      (1 - h (entry r) ^ ((1 / 3 : ℝ) * (65 / 32 - 1))) ≤ quota r)
    (hgraded : ∀ x : M, ∃ O : Set (E n), IsOpen O ∧ extChartAt IM x x ∈ O ∧
      (∀ j, ContDiffOn ℝ ∞
        (move (stageIndex entry j) (state j) (state (j + 1)) ∘ (extChartAt IM x).symm) O) ∧
      (∀ k : ℕ, ∃ A : ℝ, ∀ r, k ≤ Convergence.Checks.observedGrade (Convergence.blockExponent r) →
        ∀ j ∈ Finset.Ico (entry r) (entry (r + 1)), ∀ y ∈ O,
        ‖iteratedFDerivWithin ℝ k
          (move (stageIndex entry j) (state j) (state (j + 1)) ∘ (extChartAt IM x).symm) O y‖ ≤
          A * (C (stageIndex entry j) * h j ^ (1 / 3 : ℝ))))
    (μ : ℝ) (hμ : 0 < μ)
    (hres : FixedChartResidualBounds g (fun j ↦ position (state j)) μ h)
    {a : ℕ} (project : V →L[ℝ] E a) (ρ : ℝ)
    (derivativeCost : ℕ → ℝ≥0) (valueCost : ℕ → ℝ)
    (budgets : AmbientIncrementBudgets auxiliary
      (fun j ↦ move (stageIndex entry j) (state j) (state (j + 1))) ρ derivativeCost valueCost)
    {cb db : ℝ} :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    Reference.Draft.heightMargins (fun x ↦ project (position (state 0) x))
        (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
    ‖project‖ * ρ < cb → 2 * (‖project‖ * ρ) < db →
    let P := fun x ↦ position (state 0) x +
      ∑' j, move (stageIndex entry j) (state j) (state (j + 1)) x
    ContMDiff IM IV ∞ P ∧ IsEmbedding P ∧
      (∀ x : M, Function.Injective (mfderiv IM IV P x)) ∧
      GlobalEmbedding.Paper.inducedMetric (I := IM) P =
        (fun x ↦ (g.inner x).toLinearMap₁₂) := by
  let : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (E n) (TangentSpace IM : M → Type _) :=
    ⟨⟨auxiliary.inner, auxiliary.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  intro hb hL hη
  let F := fun j ↦ position (state j)
  let U := fun j ↦ move (stageIndex entry j) (state j) (state (j + 1))
  obtain ⟨ht, hblock⟩ := scheduled_control_bounds entry he hz h C quota h0 h1 hnext hC quotaAtEntry
  have hU : ∀ j, ContMDiff IM IV ∞ (U j) := contMDiff_of_chart_buffers U (fun x ↦ by
    obtain ⟨O, hO, hx, hreg, _⟩ := hgraded x
    exact ⟨O, hO, hx, hreg⟩)
  have hchord (j : ℕ) (x y : M) (hy : y ∈ connectedComponent x) :=
    projectedIncrement_chord_of_derivative U project derivativeCost
      (fun j ↦ (hU j).of_le (by simp)) budgets.derivativeStep j x y hy
  have hvalue (j : ℕ) (x : M) : ‖project (U j x)‖ ≤ ‖project‖ * valueCost j :=
    (project.le_opNorm (U j x)).trans
      (mul_le_mul_of_nonneg_left (budgets.valueStep j x) (norm_nonneg project))
  have hchordPrefix (N : ℕ) :
      ∑ j ∈ Finset.range N, ‖project‖ * (derivativeCost j : ℝ) ≤ ‖project‖ * ρ := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg project)
    exact (Summable.sum_le_tsum (Finset.range N) (fun j _ ↦ (derivativeCost j).property)
      budgets.derivativeSummable).trans budgets.derivativeBudget
  have hvaluePrefix (N : ℕ) :
      ∑ j ∈ Finset.range N, ‖project‖ * valueCost j ≤ ‖project‖ * ρ := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg project)
    exact (Summable.sum_le_tsum (Finset.range N) (fun j _ ↦ budgets.valueNonneg j)
      budgets.valueSummable).trans budgets.valueBudget
  obtain ⟨hLip, hval⟩ := physicalHeightBudgets F U hstep project.toLinearMap
    (fun x y ↦ y ∈ connectedComponent x) (fun x y ↦ (riemannianEDist IM x y).toReal)
    (fun j ↦ ‖project‖ * (derivativeCost j : ℝ)) (fun j ↦ ‖project‖ * valueCost j)
    (fun _ _ _ ↦ ENNReal.toReal_nonneg) hchord hvalue hchordPrefix hvaluePrefix
  exact physicalSeries_embedding_of_chart_residuals g F U hstep hF0
    (fun j ↦ C (stageIndex entry j) * h j ^ (1 / 3 : ℝ)) quota
    (fun r ↦ Finset.Ico (entry r) (entry (r + 1)))
    (fun r ↦ Convergence.Checks.observedGrade (Convergence.blockExponent r))
    Convergence.tendsto_observedGrade_atTop ht hquota (scheduled_block_cover entry he hz)
    hblock hgraded μ hμ h h0 h1 hnext hres project project.continuous
    (fun x ↦ project (F 0 x)) (fun x y ↦ (riemannianEDist IM x y).toReal)
    hb hL hη (fun x y hy ↦ Eventually.of_forall fun j ↦ hLip j x y hy)
    (fun x ↦ Eventually.of_forall fun j ↦ hval j x)

#print axioms scheduled_embedding_of_chart_residuals_and_budgets

end CriticalEmbedding.Endpoint
