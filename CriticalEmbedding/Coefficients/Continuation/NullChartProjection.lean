module

public import CriticalEmbedding.Coefficients.Continuation.CommonElection
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Projection of lower-dimensional incidence charts to real parameter coordinates.
The supplied chart cover may contain the exceptional set strictly. The chart
domains, their images, and the exceptional set need no measurability hypothesis. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set MeasureTheory
open scoped MeasureTheory

/-- The parameter image of one differentiable chart of strictly smaller
dimension has Lebesgue outer measure zero, even on an arbitrary chart subset. -/
theorem lowerDimensionalChartImageNull {d m : ℕ} (U : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → (Fin m → ℝ)) (hf : DifferentiableOn ℝ f U) (hdm : d < m) :
    volume (f '' U) = 0 := by
  have hd : (Module.finrank ℝ (Fin d → ℝ) : ℝ) < m := by
    simpa only [Module.finrank_fin_fun] using (Nat.cast_lt.mpr hdm : (d : ℝ) < m)
  have hzero : (μH[(m : ℝ)] : Measure (Fin d → ℝ)) = 0 :=
    Real.hausdorffMeasure_of_finrank_lt hd
  have hU : μH[(m : ℝ)] U = 0 := by simp [hzero]
  have himage := hf.hausdorffMeasure_image_eq_zero (Nat.cast_nonneg m) hU
  have hmeasure : (μH[(m : ℝ)] : Measure (Fin m → ℝ)) = volume := by
    simpa only [Fintype.card_fin] using (hausdorffMeasure_pi_real (ι := Fin m))
  rwa [hmeasure] at himage

/-- The exceptional set is outer-null once it is covered by countably many
genuine differentiable parameter charts of strictly smaller dimensions. -/
theorem nullOfCountableLowerDimensionalChartCover {J : Type*} [Countable J] {m : ℕ}
    (bad : Set (Fin m → ℝ)) (d : J → ℕ) (U : ∀ j, Set (Fin (d j) → ℝ))
    (f : ∀ j, (Fin (d j) → ℝ) → (Fin m → ℝ))
    (hf : ∀ j, DifferentiableOn ℝ (f j) (U j)) (hdm : ∀ j, d j < m)
    (hcover : bad ⊆ ⋃ j, f j '' U j) : volume bad = 0 :=
  measure_mono_null hcover (measure_iUnion_null fun j =>
    lowerDimensionalChartImageNull (U j) (f j) (hf j) (hdm j))

/-- Select a real parameter in a prescribed positive-measure region after
providing the chart cover for each member of the countable test menu. -/
theorem existsAvoidingChartCoveredTests {T : Type*} [Countable T] {J : T → Type*}
    [∀ t, Countable (J t)] {m : ℕ} (region : Set (Fin m → ℝ)) (hregion : 0 < volume region)
    (bad : T → Set (Fin m → ℝ)) (d : ∀ t, J t → ℕ)
    (U : ∀ t j, Set (Fin (d t j) → ℝ)) (f : ∀ t j, (Fin (d t j) → ℝ) → (Fin m → ℝ))
    (hf : ∀ t j, DifferentiableOn ℝ (f t j) (U t j)) (hdm : ∀ t j, d t j < m)
    (hcover : ∀ t, bad t ⊆ ⋃ j, f t j '' U t j) :
    ∃ p ∈ region, ∀ t, p ∉ bad t :=
  existsAvoidingCountableNull region hregion bad fun t =>
    nullOfCountableLowerDimensionalChartCover (bad t) (d t) (U t) (f t) (hf t) (hdm t) (hcover t)

#print axioms lowerDimensionalChartImageNull
#print axioms nullOfCountableLowerDimensionalChartCover
#print axioms existsAvoidingChartCoveredTests

end CriticalEmbedding.Coefficients.Continuation
