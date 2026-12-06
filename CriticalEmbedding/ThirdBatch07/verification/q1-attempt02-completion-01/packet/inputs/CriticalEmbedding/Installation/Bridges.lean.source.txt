import CriticalEmbedding.Foundations.Target
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Candidate installation interfaces

These definitions expose quantities from the installation estimates for review.
The file is independent of the finite correction and the public theorem entry.
-/

noncomputable section

open Bundle Manifold
open scoped ContDiff

namespace CriticalEmbedding.Installation

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The upper bound in the weighted chart norm of TeX 2026–2027.
Apply to maps smooth on a neighborhood of the window `U`. The nonnegative
budget includes the empty window, whose supremum norm is taken to be zero. -/
def WeightedJetBound (k : ℕ) (r : {s : ℝ // 0 < s}) (U : Set X)
    (f : X → V) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ j ≤ k, ∀ x ∈ U, (r : ℝ) ^ j * ‖iteratedFDeriv ℝ j f x‖ ≤ B

/-- Terminal coordinates for a single coordinate representative of the fixed
baseline, TeX 2296–2301. The centering translation is fixed for subsequent
increments, which are added to the physical map. -/
def nativePosition (F : X → V) (center : X) (s : {r : ℝ // 0 < r}) (y : X) : V :=
  (s : ℝ)⁻¹ • (F (center + (s : ℝ) • y) - F center)

/-- The full unnormalized residual on the original manifold, with the deficit
sign in TeX 2291–2299. All terms use the independently given metric and the
one actual map. Positive factors and chart pullbacks are applied afterwards. -/
def originalResidual {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ, E n) : M → Type _))
    (F : M → E (criticalDim n)) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E n) x) :=
  (g.inner x).toLinearMap₁₂ - GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F x

end CriticalEmbedding.Installation
