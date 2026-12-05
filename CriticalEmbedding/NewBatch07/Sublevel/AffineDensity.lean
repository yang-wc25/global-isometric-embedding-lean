import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Bounded densities under affine scaling

Translation preserves additive Haar measure. A nonzero dilation contributes
the inverse absolute volume factor to the pushforward. A bound known only on
a source set controls the pushforward of its restricted weighted measure.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open Filter MeasureTheory Measure Set
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A density bounded on a source guard gives a measure inequality for all
target sets after any fixed nonzero affine dilation. -/
theorem map_restrict_withDensity_affine_le (μ : Measure E) [IsAddHaarMeasure μ]
    (K : Set E) (ρ : E → ℝ≥0∞) (D : ℝ≥0)
    (hρ : ρ ≤ᵐ[μ.restrict K] (fun _ => (D : ℝ≥0∞)))
    (b : E) {r : ℝ} (hr : r ≠ 0) :
    ((μ.restrict K).withDensity ρ).map (fun x => b + r • x) ≤
      ((D : ℝ≥0∞) * ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹|) • μ := by
  have hguard : (μ.restrict K).withDensity ρ ≤ (D : ℝ≥0∞) • μ.restrict K := by
    simpa only [withDensity_const] using withDensity_mono hρ
  have hsource : (μ.restrict K).withDensity ρ ≤ (D : ℝ≥0∞) • μ := by
    refine hguard.trans ?_
    intro S
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_le_self S) _
  have hadd : Measurable (fun x : E => b + x) := by fun_prop
  have hscale : Measurable (fun x : E => r • x) := by fun_prop
  have haffine : Measurable (fun x : E => b + r • x) := hadd.comp hscale
  have hhaar : μ.map (fun x => b + r • x) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • μ := by
    change μ.map ((fun x : E => b + x) ∘ (fun x : E => r • x)) = _
    rw [← Measure.map_map hadd hscale, Measure.map_addHaar_smul μ hr, map_add_left_eq_self]
  calc
    _ ≤ ((D : ℝ≥0∞) • μ).map (fun x => b + r • x) := Measure.map_mono hsource haffine
    _ = _ := by rw [Measure.map_smul _ haffine.aemeasurable, hhaar, smul_smul]

/-- A globally bounded density gives the same affine domination for the full
weighted source. The coefficient is independent of the target set. -/
theorem map_withDensity_affine_le (μ : Measure E) [IsAddHaarMeasure μ]
    (ρ : E → ℝ≥0∞) (D : ℝ≥0) (hρ : ρ ≤ᵐ[μ] (fun _ => (D : ℝ≥0∞)))
    (b : E) {r : ℝ} (hr : r ≠ 0) :
    (μ.withDensity ρ).map (fun x => b + r • x) ≤
      ((D : ℝ≥0∞) * ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹|) • μ := by
  simpa only [Measure.restrict_univ] using
    map_restrict_withDensity_affine_le μ univ ρ D (by simpa only [Measure.restrict_univ] using hρ)
      b hr

end CriticalEmbedding.NewBatch07.Sublevel
