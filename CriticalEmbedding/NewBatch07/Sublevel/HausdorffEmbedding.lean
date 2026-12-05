import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Intrinsic Hausdorff measure of a Lipschitz image

Both estimates use the Hausdorff dimension parameter of the source model.
The forward map controls the size of its image. A left inverse on the
tested set gives the reverse estimate using only its behavior on that image.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open MeasureTheory Measure Set
open scoped NNReal ENNReal

variable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [EMetricSpace F] [MeasurableSpace F] [BorelSpace F]

/-- The source Haar normalization fixes one finite positive factor for the
model-dimensional Hausdorff measures of all Lipschitz images. -/
theorem exists_hausdorff_image_factor_of_haar (μ : Measure E) [IsAddHaarMeasure μ] :
    ∃ κ : ℝ≥0, 0 < κ ∧ ∀ (L : ℝ≥0) (f : E → F) (S : Set E),
      LipschitzOnWith L f S →
        (hausdorffMeasure (Module.finrank ℝ E) : Measure F) (f '' S) ≤
          (κ : ℝ≥0∞) * (L : ℝ≥0∞) ^ Module.finrank ℝ E * μ S := by
  let H : Measure E := hausdorffMeasure (Module.finrank ℝ E)
  let κ := addHaarScalarFactor H μ
  have hH : H = κ • μ := isAddLeftInvariant_eq_smul H μ
  refine ⟨κ, addHaarScalarFactor_pos_of_isAddHaarMeasure H μ, ?_⟩
  intro L f S hf
  have hs : H S = (κ : ℝ≥0∞) * μ S := congrArg (fun η : Measure E => η S) hH
  calc
    (hausdorffMeasure (Module.finrank ℝ E) : Measure F) (f '' S)
        ≤ (L : ℝ≥0∞) ^ Module.finrank ℝ E * H S := by
      simpa only [ENNReal.rpow_natCast] using
        hf.hausdorffMeasure_image_le (d := (Module.finrank ℝ E : ℝ)) (Nat.cast_nonneg _)
    _ = (κ : ℝ≥0∞) * (L : ℝ≥0∞) ^ Module.finrank ℝ E * μ S := by
      rw [hs]
      ac_rfl

/-- An actual left inverse Lipschitz on the image controls the original
Haar measure by the intrinsic Hausdorff measure of that same image. -/
theorem exists_haar_factor_of_hausdorff_image_left_inverse
    (μ : Measure E) [IsAddHaarMeasure μ] :
    ∃ κ : ℝ≥0, 0 < κ ∧ ∀ (L : ℝ≥0) (f : E → F) (g : F → E) (S : Set E),
      LeftInvOn g f S → LipschitzOnWith L g (f '' S) →
        μ S ≤ (κ : ℝ≥0∞) * (L : ℝ≥0∞) ^ Module.finrank ℝ E *
          (hausdorffMeasure (Module.finrank ℝ E) : Measure F) (f '' S) := by
  let H : Measure E := hausdorffMeasure (Module.finrank ℝ E)
  let κ := addHaarScalarFactor μ H
  have hμ : μ = κ • H := isAddLeftInvariant_eq_smul μ H
  refine ⟨κ, addHaarScalarFactor_pos_of_isAddHaarMeasure μ H, ?_⟩
  intro L f g S hleft hg
  let HF : Measure F := hausdorffMeasure (Module.finrank ℝ E)
  have hback : H S ≤ (L : ℝ≥0∞) ^ Module.finrank ℝ E * HF (f '' S) := by
    simpa only [hleft.image_image, ENNReal.rpow_natCast] using
      hg.hausdorffMeasure_image_le (d := (Module.finrank ℝ E : ℝ)) (Nat.cast_nonneg _)
  calc
    μ S = (κ : ℝ≥0∞) * H S := congrArg (fun η : Measure E => η S) hμ
    _ ≤ (κ : ℝ≥0∞) * ((L : ℝ≥0∞) ^ Module.finrank ℝ E * HF (f '' S)) :=
      mul_le_mul_right hback _
    _ = (κ : ℝ≥0∞) * (L : ℝ≥0∞) ^ Module.finrank ℝ E * HF (f '' S) :=
      (mul_assoc _ _ _).symm

end CriticalEmbedding.NewBatch07.Sublevel
