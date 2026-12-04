import CriticalEmbedding.Endpoint.IncrementBudgets
import CriticalEmbedding.Endpoint.SeriesEndpoint

/-!
# One physical sequence, including its height charges

This consumer uses the same increment in the recurrence, derivative bounds,
original metric residual and height estimates. Its conclusion names the sum
of that increment sequence in the original critical-dimensional target.

Producing the reference and the stated operation estimates on every eligible
closed manifold remains the construction's responsibility. This theorem is
not a proof of the unconditional `PrescribedMetricTarget`.
-/

noncomputable section

open Filter Manifold Bundle Topology
open scoped ContDiff

namespace CriticalEmbedding.Endpoint

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

/-- Finite physical increment budgets imply the height hypotheses of the
smooth metric-series endpoint. The initial height is the installed map's
actual projection, so installation is not charged again. -/
theorem physicalSeries_embedding_of_increment_budgets
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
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
    {a : ℕ} (project : V →L[ℝ] E a) (d : M → M → ℝ) {cb db L η : ℝ}
    (hb : Reference.Draft.heightMargins (fun x ↦ project (F 0 x)) d cb db)
    (hL : L < cb) (hη : 2 * η < db)
    (hd : ∀ x y, y ∈ connectedComponent x → 0 ≤ d x y)
    (chordCost valueCost : ℕ → ℝ)
    (hchordStep : ∀ j x y, y ∈ connectedComponent x →
      ‖project (U j x) - project (U j y)‖ ≤ chordCost j * d x y)
    (hvalueStep : ∀ j x, ‖project (U j x)‖ ≤ valueCost j)
    (hchordBudget : ∀ N, ∑ j ∈ Finset.range N, chordCost j ≤ L)
    (hvalueBudget : ∀ N, ∑ j ∈ Finset.range N, valueCost j ≤ η) :
    let P := fun x ↦ F 0 x + ∑' j, U j x
    ContMDiff IM IV ∞ P ∧ IsEmbedding P ∧
      (∀ x : M, Function.Injective (mfderiv IM IV P x)) ∧
      GlobalEmbedding.Paper.inducedMetric (I := IM) P =
        (fun x ↦ (g.inner x).toLinearMap₁₂) := by
  obtain ⟨hLip, hval⟩ := physicalHeightBudgets F U hstep project.toLinearMap
    (fun x y ↦ y ∈ connectedComponent x) d chordCost valueCost hd
    hchordStep hvalueStep hchordBudget hvalueBudget
  exact physicalSeries_embedding g F U hstep hF0 t quota B widthExponent hwidth0 hwidthNext
    ht0 hquota hcover hblock hgraded μ hμ h hpos0 hsmall hnext hres project project.continuous
    (fun x ↦ project (F 0 x)) d hb hL hη
    (fun x y hxy ↦ Eventually.of_forall fun N ↦ hLip N x y hxy)
    (fun x ↦ Eventually.of_forall fun N ↦ hval N x)

#print axioms physicalSeries_embedding_of_increment_budgets

end CriticalEmbedding.Endpoint
