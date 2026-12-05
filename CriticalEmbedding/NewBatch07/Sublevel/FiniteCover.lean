import CriticalEmbedding.NewBatch07.Sublevel.Sublevel

/-!
# One exponent on a finite covering

Each local estimate may use a different derivative order. For thresholds in
`(0,1]`, their common exponent is the smallest exponent. The finite sum of
constants is explicit and independent of the tested threshold.
-/

open MeasureTheory Set
open scoped BigOperators

namespace CriticalEmbedding.NewBatch07.Sublevel

/-- Finite subadditivity and monotonicity in the exponent retain a common
power estimate. The sets need not be measurable. -/
theorem measure_finite_biUnion_le_common_power
    {X ι : Type*} [MeasurableSpace X] (μ : Measure X) (s : Finset ι)
    (S : ι → Set X) (C β : ι → ℝ) {α t : ℝ}
    (hC : ∀ i ∈ s, 0 ≤ C i) (hβ : ∀ i ∈ s, α ≤ β i)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (hbound : ∀ i ∈ s, μ (S i) ≤ ENNReal.ofReal (C i * t ^ β i)) :
    μ (⋃ i ∈ s, S i) ≤ ENNReal.ofReal ((∑ i ∈ s, C i) * t ^ α) := by
  calc
    μ (⋃ i ∈ s, S i) ≤ ∑ i ∈ s, μ (S i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (C i * t ^ α) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (hbound i hi).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge ht ht1 (hβ i hi)) (hC i hi)))
    _ = ENNReal.ofReal ((∑ i ∈ s, C i) * t ^ α) := by
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun i hi => mul_nonneg (hC i hi) (Real.rpow_nonneg ht.le _)), Finset.sum_mul]

/-- A common positive maximum order gives exponent `1/A`. The constants can
already include transverse volumes and coordinate density bounds. -/
theorem measure_finite_biUnion_le_max_order
    {X ι : Type*} [MeasurableSpace X] (μ : Measure X) (s : Finset ι)
    (S : ι → Set X) (C : ι → ℝ) (order : ι → ℕ) {A : ℕ} {t : ℝ}
    (hC : ∀ i ∈ s, 0 ≤ C i)
    (horder : ∀ i ∈ s, 0 < order i ∧ order i ≤ A)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (hbound : ∀ i ∈ s, μ (S i) ≤ ENNReal.ofReal (C i * t ^ ((order i : ℝ)⁻¹))) :
    μ (⋃ i ∈ s, S i) ≤ ENNReal.ofReal ((∑ i ∈ s, C i) * t ^ ((A : ℝ)⁻¹)) := by
  apply measure_finite_biUnion_le_common_power μ s S C (fun i => ((order i : ℝ)⁻¹))
    hC (fun i hi => ?_) ht ht1 hbound
  exact inv_anti₀ (Nat.cast_pos.mpr (horder i hi).1) (Nat.cast_le.mpr (horder i hi).2)

/-- A covered set inherits the same estimate without discarding overlaps. -/
theorem measure_le_common_power_of_finite_cover
    {X ι : Type*} [MeasurableSpace X] (μ : Measure X) (s : Finset ι)
    {S : Set X} (localSets : ι → Set X) (C β : ι → ℝ) {α t : ℝ}
    (hcover : S ⊆ ⋃ i ∈ s, localSets i)
    (hC : ∀ i ∈ s, 0 ≤ C i) (hβ : ∀ i ∈ s, α ≤ β i)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (hbound : ∀ i ∈ s, μ (localSets i) ≤ ENNReal.ofReal (C i * t ^ β i)) :
    μ S ≤ ENNReal.ofReal ((∑ i ∈ s, C i) * t ^ α) :=
  (measure_mono hcover).trans
    (measure_finite_biUnion_le_common_power μ s localSets C β hC hβ ht ht1 hbound)

end CriticalEmbedding.NewBatch07.Sublevel
