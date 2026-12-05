import CriticalEmbedding.NewBatch07.Sublevel.ContinuousParameterSublevel
import CriticalEmbedding.NewBatch07.Sublevel.ParametricWitness

/-!
# Uniform sublevel estimates for a compact family of angular slices

At a marked parameter and angle a nonzero analytic angular germ gives a
unit direction. Joint smoothness keeps that same directional derivative
away from zero on a product neighborhood. The box and its measure constant
therefore work for every guarded parameter in this neighborhood.
-/

open Filter Set MeasureTheory Measure
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch07.Sublevel

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P × E → ℝ} {U : Set (P × E)}

private theorem angular_slice_contDiffAt_of_joint (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (w : P × E) (hw : w ∈ U) :
    ContDiffAt ℝ ∞ (fun y => f (w.1, y)) w.2 :=
  (hf.contDiffAt (hU.mem_nhds hw)).fun_comp w.2
    (show ContDiffAt ℝ ∞ (fun y : E => (w.1, y)) w.2 by fun_prop)

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {P₀ : Set P} {K : Set E}

/-- Uniform sublevel decay on a compact parameter set and compact angular
guard. The same constant, threshold and exponent work for every guarded
parameter. Joint analyticity is unnecessary: analyticity is used only for
the angular slices at the tested marks. -/
theorem exists_uniform_analytic_sublevel_bound (μ : Measure E) [IsAddHaarMeasure μ]
    (hP : IsCompact P₀) (hK : IsCompact K) (hU : IsOpen U) (hcover : P₀ ×ˢ K ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hmeas : ∀ p ∈ P₀, Measurable (fun y => f (p, y)))
    (ha : ∀ p ∈ P₀, ∀ x ∈ K, AnalyticAt ℝ (fun y => f (p, y)) x)
    (hn : ∀ p ∈ P₀, ∀ x ∈ K, ¬ ∀ᶠ y in 𝓝 x, f (p, y) = 0) :
    ∃ (C ε : ℝ) (A : ℕ), 0 < C ∧ 0 < ε ∧ 0 < A ∧
      ∀ p ∈ P₀, ∀ t : ℝ, 0 < t → t < ε →
        μ {x ∈ K | |f (p, x)| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  apply exists_uniform_sublevel_of_continuous_angular_jets μ hP hK hU hcover
    (angular_slice_contDiffAt_of_joint hU hf) _ hmeas ha hn
  intro a e
  exact continuousOn_angular_iteratedDeriv_of_contDiffOn hU (hf.of_le (by simp)) e

/-- Local chart version. Joint smoothness on the open host and angular
analyticity at the guarded marks suffice. The values outside the chart do
not enter the estimate. -/
theorem exists_uniform_analytic_sublevel_bound_of_open_host
    (μ : Measure E) [IsAddHaarMeasure μ]
    (hP : IsCompact P₀) (hK : IsCompact K) (hU : IsOpen U) (hcover : P₀ ×ˢ K ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (ha : ∀ p ∈ P₀, ∀ x ∈ K, AnalyticAt ℝ (fun y => f (p, y)) x)
    (hn : ∀ p ∈ P₀, ∀ x ∈ K, ¬ ∀ᶠ y in 𝓝 x, f (p, y) = 0) :
    ∃ (C ε : ℝ) (A : ℕ), 0 < C ∧ 0 < ε ∧ 0 < A ∧
      ∀ p ∈ P₀, ∀ t : ℝ, 0 < t → t < ε →
        μ {x ∈ K | |f (p, x)| ≤ t} ≤ ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  apply exists_uniform_sublevel_of_continuous_angular_jets_on_open_host μ hP hK hU hcover
    (angular_slice_contDiffAt_of_joint hU hf) _ ha hn
  intro a e
  exact continuousOn_angular_iteratedDeriv_of_contDiffOn hU (hf.of_le (by simp)) e

end CriticalEmbedding.NewBatch07.Sublevel
