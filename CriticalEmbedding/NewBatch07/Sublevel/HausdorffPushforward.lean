import CriticalEmbedding.NewBatch07.Sublevel.HausdorffEmbedding
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Pushed-forward Haar measure and Hausdorff measure on a chart image

Both measures are tested on the same part of the actual image. Its
Hausdorff dimension parameter is the real dimension of the source model.
The inverse Lipschitz constant controls the forward pushforward, while the
forward Lipschitz constant controls Hausdorff measure on the image.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The two positive normalizations depend only on the source Haar measure.
The image carries Hausdorff measure in the dimension of the source. -/
theorem exists_haar_hausdorff_pushforward_factors
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [EMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] :
    ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧
      ∀ (Lf Lg : ℝ≥0) (f : E → F) (g : F → E) (K : Set E),
        MeasurableSet K → LeftInvOn g f K →
        LipschitzOnWith Lf f K → LipschitzOnWith Lg g (f '' K) →
        (μ.restrict K).map f ≤ ((a : ℝ≥0∞) * (Lg : ℝ≥0∞) ^ Module.finrank ℝ E) •
          (Measure.hausdorffMeasure (Module.finrank ℝ E) : Measure F).restrict (f '' K) ∧
        (Measure.hausdorffMeasure (Module.finrank ℝ E) : Measure F).restrict (f '' K) ≤
          ((b : ℝ≥0∞) * (Lf : ℝ≥0∞) ^ Module.finrank ℝ E) • (μ.restrict K).map f := by
  obtain ⟨a, ha, hreverse⟩ := exists_haar_factor_of_hausdorff_image_left_inverse (F := F) μ
  obtain ⟨b, hb, hforward⟩ := exists_hausdorff_image_factor_of_haar (F := F) μ
  refine ⟨a, b, ha, hb, ?_⟩
  intro Lf Lg f g K hK hleft hf hg
  let H : Measure F := Measure.hausdorffMeasure (Module.finrank ℝ E)
  have hpush (A : Set F) (hA : MeasurableSet A) :
      (μ.restrict K).map f A = μ ((f ⁻¹' A) ∩ K) := by
    rw [Measure.map_apply_of_aemeasurable (hf.continuousOn.aemeasurable hK) hA,
      Measure.restrict_apply' hK]
  have harea (A : Set F) (hA : MeasurableSet A) : H.restrict (f '' K) A = H (f '' ((f ⁻¹' A) ∩ K)) := by
    rw [Measure.restrict_apply hA, image_preimage_inter]
  change (μ.restrict K).map f ≤ ((a : ℝ≥0∞) * (Lg : ℝ≥0∞) ^ Module.finrank ℝ E) • H.restrict (f '' K) ∧
    H.restrict (f '' K) ≤ ((b : ℝ≥0∞) * (Lf : ℝ≥0∞) ^ Module.finrank ℝ E) • (μ.restrict K).map f
  constructor
  · apply Measure.le_iff.mpr
    intro A hA
    rw [Measure.smul_apply, smul_eq_mul, hpush A hA, harea A hA]
    exact hreverse Lg f g ((f ⁻¹' A) ∩ K)
      (fun _ hx => hleft hx.2) (hg.mono (image_mono inter_subset_right))
  · apply Measure.le_iff.mpr
    intro A hA
    rw [Measure.smul_apply, smul_eq_mul, hpush A hA, harea A hA]
    exact hforward Lf f ((f ⁻¹' A) ∩ K) (hf.mono inter_subset_right)

end CriticalEmbedding.NewBatch07.Sublevel
