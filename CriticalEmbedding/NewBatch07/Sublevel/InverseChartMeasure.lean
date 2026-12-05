import CriticalEmbedding.NewBatch07.Sublevel.HaarLipschitz
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Restricted pushforwards from Lipschitz inverse charts

On a measurable source guard, a left inverse identifies the tested preimages
with subsets of inverse images traced from the actual chart range. The Haar
normalization factors are fixed before the chart, guard and inverse Lipschitz
constant are chosen. The density comparison also uses only measurability for
the source measure being pushed forward.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open MeasureTheory Set Filter
open scoped ENNReal NNReal

/-- A left inverse which is Lipschitz on the image of the actual source guard
controls the forward pushforward. The measure normalization is fixed once for
the two spaces and measures. -/
theorem exists_inverse_map_haar_factor
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) (ν : Measure F) [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ κ : ℝ≥0, 0 < κ ∧ ∀ (L : ℝ≥0) (f : E → F) (g : F → E) (K : Set E),
      MeasurableSet K → AEMeasurable f (μ.restrict K) → LeftInvOn g f K →
      LipschitzOnWith L g (f '' K) →
      (μ.restrict K).map f ≤ ((κ : ℝ≥0∞) * (L : ℝ≥0∞) ^ Module.finrank ℝ E) • ν := by
  obtain ⟨κ, hκ, himage⟩ := exists_haar_lipschitz_image_factor ν μ hdim.symm
  refine ⟨κ, hκ, ?_⟩
  intro L f g K hK hf hleft hg
  apply Measure.le_iff.mpr
  intro A hA
  have hsub : (f ⁻¹' A) ∩ K ⊆ g '' ((f '' K) ∩ A) := by
    intro x hx
    exact ⟨f x, ⟨mem_image_of_mem f hx.2, hx.1⟩, hleft hx.2⟩
  rw [Measure.map_apply_of_aemeasurable hf hA, Measure.restrict_apply' hK,
    Measure.smul_apply, smul_eq_mul]
  calc
    μ ((f ⁻¹' A) ∩ K) ≤ μ (g '' ((f '' K) ∩ A)) := measure_mono hsub
    _ ≤ (κ : ℝ≥0∞) * (L : ℝ≥0∞) ^ Module.finrank ℝ E * ν ((f '' K) ∩ A) := by
      simpa only [← hdim] using himage L g ((f '' K) ∩ A) (hg.mono inter_subset_left)
    _ ≤ _ := mul_le_mul_right (measure_mono inter_subset_right) _

/-- Transfer an actual pushforward bound to an almost everywhere bounded
density on its source. In a local chart, take `σ = μ.restrict K`. -/
theorem map_withDensity_le_of_map_le_smul
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (σ : Measure E) (ν : Measure F) (f : E → F) (hf : AEMeasurable f σ)
    (ρ : E → ℝ≥0∞) (D : ℝ≥0) (hρ : ρ ≤ᵐ[σ] (fun _ => (D : ℝ≥0∞)))
    {C : ℝ≥0∞} (hmap : σ.map f ≤ C • ν) :
    (σ.withDensity ρ).map f ≤ ((D : ℝ≥0∞) * C) • ν := by
  have hdom : σ.withDensity ρ ≤ (D : ℝ≥0∞) • σ := by
    simpa only [withDensity_const] using withDensity_mono hρ
  have hweighted : AEMeasurable f (σ.withDensity ρ) :=
    hf.mono_ac (withDensity_absolutelyContinuous σ ρ)
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply_of_aemeasurable hweighted hA, Measure.smul_apply, smul_eq_mul]
  calc
    σ.withDensity ρ (f ⁻¹' A) ≤ ((D : ℝ≥0∞) • σ) (f ⁻¹' A) := hdom _
    _ = (D : ℝ≥0∞) * σ.map f A := by
      rw [Measure.map_apply_of_aemeasurable hf hA, Measure.smul_apply, smul_eq_mul]
    _ ≤ (D : ℝ≥0∞) * (C * ν A) := mul_le_mul_right (hmap A) _
    _ = _ := (mul_assoc _ _ _).symm

end CriticalEmbedding.NewBatch07.Sublevel
