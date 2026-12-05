import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Lipschitz images for two given Haar measures

Top-dimensional Hausdorff measure supplies the Lipschitz image estimate.
Normalizing the source and target measures once gives a factor shared by all
maps and subsets of the two spaces.
-/

open MeasureTheory Measure
open scoped NNReal ENNReal

namespace CriticalEmbedding.NewBatch07.Sublevel

variable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

/-- The single positive factor converts the two Haar normalizations. The set
and its actual image may be arbitrary. -/
theorem exists_haar_lipschitz_image_factor (μ : Measure E) (ν : Measure F)
    [IsAddHaarMeasure μ] [IsAddHaarMeasure ν]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ κ : ℝ≥0, 0 < κ ∧ ∀ (L : ℝ≥0) (g : E → F) (S : Set E),
      LipschitzOnWith L g S →
        ν (g '' S) ≤ (κ : ℝ≥0∞) * (L : ℝ≥0∞) ^ Module.finrank ℝ E * μ S := by
  let HE : Measure E := hausdorffMeasure (Module.finrank ℝ E)
  let HF : Measure F := hausdorffMeasure (Module.finrank ℝ F)
  let a := addHaarScalarFactor ν HF
  let b := addHaarScalarFactor HE μ
  have ha : 0 < a := addHaarScalarFactor_pos_of_isAddHaarMeasure ν HF
  have hb : 0 < b := addHaarScalarFactor_pos_of_isAddHaarMeasure HE μ
  have hν : ν = a • HF := isAddLeftInvariant_eq_smul ν HF
  have hμ : HE = b • μ := isAddLeftInvariant_eq_smul HE μ
  refine ⟨a * b, mul_pos ha hb, ?_⟩
  intro L g S hg
  have hH : HF (g '' S) ≤ (L : ℝ≥0∞) ^ Module.finrank ℝ E * HE S := by
    dsimp only [HE, HF]
    rw [← hdim]
    simpa only [ENNReal.rpow_natCast] using
      hg.hausdorffMeasure_image_le (d := (Module.finrank ℝ E : ℝ)) (Nat.cast_nonneg _)
  have hs : HE S = (b : ℝ≥0∞) * μ S :=
    congrArg (fun θ : Measure E => θ S) hμ
  calc
    ν (g '' S) = (a : ℝ≥0∞) * HF (g '' S) :=
      congrArg (fun θ : Measure F => θ (g '' S)) hν
    _ ≤ (a : ℝ≥0∞) * ((L : ℝ≥0∞) ^ Module.finrank ℝ E * HE S) :=
      mul_le_mul_right hH _
    _ = ((a * b : ℝ≥0) : ℝ≥0∞) * (L : ℝ≥0∞) ^ Module.finrank ℝ E * μ S := by
      rw [hs, ENNReal.coe_mul]
      ac_rfl

/-- For a self-map and the same Haar measure on both sides the normalization
factor is exactly one. The natural exponent includes dimension zero. -/
theorem haar_lipschitz_image_le_self (μ : Measure E) [IsAddHaarMeasure μ]
    {L : ℝ≥0} {g : E → E} {S : Set E} (hg : LipschitzOnWith L g S) :
    μ (g '' S) ≤ (L : ℝ≥0∞) ^ Module.finrank ℝ E * μ S := by
  let H : Measure E := hausdorffMeasure (Module.finrank ℝ E)
  let a := addHaarScalarFactor μ H
  have hμ : μ = a • H := isAddLeftInvariant_eq_smul μ H
  have heq (T : Set E) : μ T = (a : ℝ≥0∞) * H T :=
    congrArg (fun θ : Measure E => θ T) hμ
  have hH : H (g '' S) ≤ (L : ℝ≥0∞) ^ Module.finrank ℝ E * H S := by
    simpa only [ENNReal.rpow_natCast] using
      hg.hausdorffMeasure_image_le (d := (Module.finrank ℝ E : ℝ)) (Nat.cast_nonneg _)
  calc
    μ (g '' S) = (a : ℝ≥0∞) * H (g '' S) := heq _
    _ ≤ (a : ℝ≥0∞) * ((L : ℝ≥0∞) ^ Module.finrank ℝ E * H S) :=
      mul_le_mul_right hH _
    _ = (L : ℝ≥0∞) ^ Module.finrank ℝ E * μ S := by
      rw [heq S]
      ac_rfl

end CriticalEmbedding.NewBatch07.Sublevel
