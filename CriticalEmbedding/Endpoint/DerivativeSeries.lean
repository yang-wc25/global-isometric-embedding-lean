import CriticalEmbedding.Endpoint.PhysicalSeries
import CriticalEmbedding.Endpoint.PathHeight

/-!
# Derivative budgets of the same physical correction sequence

The auxiliary metric is supplied explicitly and determines both the intrinsic
component distance and the tangent-vector norm in every derivative bound. The
prescribed metric `g` remains the independent metric in the conclusion.

All increments are proved smooth from the same fixed chart buffers used for
series convergence. Their actual derivatives and values are charged through a
single fixed continuous linear height projection (TeX 3664–3715).
-/

noncomputable section

open Filter Manifold Bundle Topology
open scoped ENNReal NNReal ContDiff

namespace CriticalEmbedding.Endpoint

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

omit [CompactSpace M] [T2Space M] [IsManifold IM ∞ M] in
/-- Smooth representatives on an open coordinate buffer at every point give
smoothness of the original maps, independently of any convergence statement. -/
theorem contMDiff_of_chart_buffers (U : ℕ → M → V)
    (hchart : ∀ x : M, ∃ O : Set (E n), IsOpen O ∧ extChartAt IM x x ∈ O ∧
      ∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) O) :
    ∀ j, ContMDiff IM IV ∞ (U j) := by
  intro j x
  obtain ⟨O, hO, hx, hU⟩ := hchart x
  exact GlobalEmbedding.Offline.contMDiffAt_of_contDiffOn_extChartAt hO hx (hU j)

/-- Ambient derivative and value budgets imply the complete same-map endpoint.
No separate pairwise height-Lipschitz or limit-map injectivity assumption is used. -/
theorem physicalSeries_embedding_of_derivative_budgets
    (g auxiliary : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F U : ℕ → M → V) (hstep : ∀ j x, F (j + 1) x = F j x + U j x)
    (hF0 : ContMDiff IM IV ∞ (F 0))
    (t quota : ℕ → ℝ) (B : ℕ → Finset ℕ)
    (widthExponent : ℕ → ℝ) (hwidth0 : widthExponent 0 = 1 / 32768)
    (hwidthNext : ∀ r, widthExponent (r + 1) = (129 / 130 : ℝ) * widthExponent r)
    (ht0 : 0 ≤ t) (hquota : Summable quota) (hcover : ∀ j, ∃! r, j ∈ B r)
    (hblock : ∀ r, ∑ j ∈ B r, t j ≤ quota r)
    (hgraded : ∀ x : M, ∃ O : Set (E n),
      IsOpen O ∧ extChartAt IM x x ∈ O ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) O) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ r, k ≤ Convergence.Checks.observedGrade (widthExponent r) →
        ∀ j ∈ B r, ∀ y ∈ O,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) O y‖ ≤ C * t j))
    (μ : ℝ) (hμ : 0 < μ) (h : ℕ → ℝ) (hpos0 : 0 < h 0) (hsmall : h 0 < 1)
    (hnext : ∀ j, h (j + 1) = (h j) ^ (65 / 32 : ℝ))
    (hres : ∀ x : M, ∃ e : Module.Basis (Fin n) ℝ (TangentSpace IM x),
      ∀ i k, ∃ C : ℝ, ∀ᶠ j in atTop,
      ‖Installation.originalResidual g (F j) x (e i) (e k)‖ ≤ (μ ^ 2 * h j) * C)
    {a : ℕ} (project : V →L[ℝ] E a) {cb db L η : ℝ}
    (derivativeCost : ℕ → ℝ≥0) (valueCost : ℕ → ℝ)
    (hvalueNonneg : ∀ j, 0 ≤ valueCost j)
    (hderivativeSum : Summable (fun j ↦ (derivativeCost j : ℝ)))
    (hvalueSum : Summable valueCost)
    (hderivativeBudget : ‖project‖ * (∑' j, (derivativeCost j : ℝ)) ≤ L)
    (hvalueBudget : ‖project‖ * (∑' j, valueCost j) ≤ η)
    (hvalueStep : ∀ j x, ‖U j x‖ ≤ valueCost j) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    Reference.Draft.heightMargins (fun x ↦ project (F 0 x))
        (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
    L < cb → 2 * η < db →
    (∀ j x (v : TangentSpace IM x),
      ‖mfderiv IM IV (U j) x v‖ₑ ≤ (derivativeCost j : ℝ≥0∞) * ‖v‖ₑ) →
    let P := fun x ↦ F 0 x + ∑' j, U j x
    ContMDiff IM IV ∞ P ∧ IsEmbedding P ∧
      (∀ x : M, Function.Injective (mfderiv IM IV P x)) ∧
      GlobalEmbedding.Paper.inducedMetric (I := IM) P =
        (fun x ↦ (g.inner x).toLinearMap₁₂) := by
  let : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (E n) (TangentSpace IM : M → Type _) :=
    ⟨⟨auxiliary.inner, auxiliary.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  intro hb hL hη hD
  have hU : ∀ j, ContMDiff IM IV ∞ (U j) := contMDiff_of_chart_buffers U (fun x ↦ by
    obtain ⟨O, hO, hx, hreg, _⟩ := hgraded x
    exact ⟨O, hO, hx, hreg⟩)
  have hchord (j : ℕ) (x y : M) (hy : y ∈ connectedComponent x) :=
    projectedIncrement_chord_of_derivative U project derivativeCost
      (fun j ↦ (hU j).of_le (by simp)) hD j x y hy
  have hvalue (j : ℕ) (x : M) : ‖project (U j x)‖ ≤ ‖project‖ * valueCost j :=
    (project.le_opNorm (U j x)).trans
      (mul_le_mul_of_nonneg_left (hvalueStep j x) (norm_nonneg project))
  have hchordPrefix (N : ℕ) :
      ∑ j ∈ Finset.range N, ‖project‖ * (derivativeCost j : ℝ) ≤ L := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left
      (Summable.sum_le_tsum (Finset.range N) (fun j _ ↦ (derivativeCost j).property)
        hderivativeSum) (norm_nonneg project)).trans hderivativeBudget
  have hvaluePrefix (N : ℕ) :
      ∑ j ∈ Finset.range N, ‖project‖ * valueCost j ≤ η := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left
      (Summable.sum_le_tsum (Finset.range N) (fun j _ ↦ hvalueNonneg j) hvalueSum)
      (norm_nonneg project)).trans hvalueBudget
  exact physicalSeries_embedding_of_increment_budgets g F U hstep hF0 t quota B
    widthExponent hwidth0 hwidthNext ht0 hquota hcover hblock hgraded μ hμ h
    hpos0 hsmall hnext hres project (fun x y ↦ (riemannianEDist IM x y).toReal)
    hb hL hη (fun _ _ _ ↦ ENNReal.toReal_nonneg)
    (fun j ↦ ‖project‖ * (derivativeCost j : ℝ)) (fun j ↦ ‖project‖ * valueCost j)
    hchord hvalue hchordPrefix hvaluePrefix

#print axioms contMDiff_of_chart_buffers
#print axioms physicalSeries_embedding_of_derivative_budgets

end CriticalEmbedding.Endpoint
