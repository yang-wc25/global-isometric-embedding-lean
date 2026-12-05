import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.Compact

/-!
# Angular sublevels under bounded sampling densities

Only the density on the tested guard enters the estimate. A parameter-dependent
density continuous on a compact parameter-angle product has one bound for all
parameters and thresholds. The measure being estimated is the actual measure
obtained by integrating this density against the chart measure.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open Filter MeasureTheory Measure Set
open scoped ENNReal NNReal

/-- A density bounded almost everywhere on the guard transfers an existing
power estimate, multiplying its coefficient by one threshold-independent
factor. No measurability assumption on the sublevel set itself is needed. -/
theorem withDensity_sublevel_le_of_ae_bound
    {P E : Type*} [MeasurableSpace E] (μ : Measure E) {Q : Set P} {K : Set E}
    (hK : MeasurableSet K) (ρ : P → E → ℝ≥0∞) (D : ℝ≥0)
    (hρ : ∀ q ∈ Q, ρ q ≤ᵐ[μ.restrict K] (fun _ => (D : ℝ≥0∞)))
    (f : P → E → ℝ) {C β ε : ℝ}
    (hbound : ∀ q ∈ Q, ∀ t : ℝ, 0 < t → t < ε →
      μ {x ∈ K | |f q x| ≤ t} ≤ ENNReal.ofReal (C * t ^ β)) :
    ∀ q ∈ Q, ∀ t : ℝ, 0 < t → t < ε →
      (μ.withDensity (ρ q)) {x ∈ K | |f q x| ≤ t} ≤
        ENNReal.ofReal (((D : ℝ) * C) * t ^ β) := by
  intro q hq t ht hsmall
  let S := {x ∈ K | |f q x| ≤ t}
  have hSK : S ⊆ K := fun _ hx => hx.1
  have hdom : (μ.restrict K).withDensity (ρ q) ≤ (D : ℝ≥0∞) • μ.restrict K := by
    simpa only [withDensity_const] using withDensity_mono (hρ q hq)
  calc
    (μ.withDensity (ρ q)) S = ((μ.restrict K).withDensity (ρ q)) S := by
      rw [← restrict_withDensity hK, Measure.restrict_eq_self _ hSK]
    _ ≤ ((D : ℝ≥0∞) • μ.restrict K) S := hdom S
    _ = (D : ℝ≥0∞) * μ S := by simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_eq_self μ hSK]
    _ ≤ (D : ℝ≥0∞) * ENNReal.ofReal (C * t ^ β) := mul_le_mul_right (hbound q hq t ht hsmall) _
    _ = ENNReal.ofReal (((D : ℝ) * C) * t ^ β) := by
      rw [mul_assoc, ENNReal.ofReal_mul (show 0 ≤ (D : ℝ) from D.2), ENNReal.ofReal_coe_nnreal]

/-- A continuous, finite, nonnegative density on a compact parameter-angle
guard supplies its own finite bound. The same multiplier works for all test
functions on that guard, with the original exponent and threshold. -/
theorem exists_compact_density_sublevel_factor
    {P E : Type*} [TopologicalSpace P] [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E)
    {Q : Set P} {K : Set E} (hQ : IsCompact Q) (hK : IsCompact K)
    {ρ : P × E → ℝ≥0} (hρ : ContinuousOn ρ (Q ×ˢ K)) :
    ∃ D : ℝ≥0, (∀ q ∈ Q, ∀ x ∈ K, ρ (q, x) ≤ D) ∧
      ∀ (f : P → E → ℝ) (C β ε : ℝ),
      (∀ q ∈ Q, ∀ t : ℝ, 0 < t → t < ε →
        μ {x ∈ K | |f q x| ≤ t} ≤ ENNReal.ofReal (C * t ^ β)) →
      ∀ q ∈ Q, ∀ t : ℝ, 0 < t → t < ε →
        (μ.withDensity (fun x => (ρ (q, x) : ℝ≥0∞))) {x ∈ K | |f q x| ≤ t} ≤
          ENNReal.ofReal (((D : ℝ) * C) * t ^ β) := by
  obtain ⟨D, hD⟩ := (hQ.prod hK).bddAbove_image hρ
  have hpoint (q : P) (hq : q ∈ Q) (x : E) (hx : x ∈ K) : ρ (q, x) ≤ D :=
    hD (mem_image_of_mem ρ (show (q, x) ∈ Q ×ˢ K from ⟨hq, hx⟩))
  refine ⟨D, hpoint, ?_⟩
  intro f C β ε hbound
  exact withDensity_sublevel_le_of_ae_bound μ hK.measurableSet (fun q x => ρ (q, x)) D
    (fun q hq => ae_restrict_of_forall_mem hK.measurableSet
      (fun x hx => ENNReal.coe_le_coe.mpr (hpoint q hq x hx))) f hbound

end CriticalEmbedding.NewBatch07.Sublevel
