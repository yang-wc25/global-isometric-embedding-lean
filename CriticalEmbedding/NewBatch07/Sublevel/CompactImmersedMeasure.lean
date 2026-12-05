import CriticalEmbedding.NewBatch07.Sublevel.HausdorffPushforward
import CriticalEmbedding.NewBatch07.Sublevel.InverseChartMeasure
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity

/-!
# Intrinsic Hausdorff measure on the image of a compact actual chart

Both Lipschitz constants are produced from C¹ germs of the given forward
map and its given guarded left inverse. The ambient space need not have the
same dimension as the parameter space. Hausdorff measure has the parameter
dimension and is restricted to the actual image of the same compact guard.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open MeasureTheory Set Filter
open scoped ENNReal NNReal

private theorem exists_lipschitzOn_compact_of_actual_germs
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) {K : Set E} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro x hx
  obtain ⟨L, t, ht, hLip⟩ := (hf x hx).exists_lipschitzOnWith
  exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hLip⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The actual pushforward and the intrinsic Hausdorff measure on the same
compact image bound each other by finite positive constants. Only a guarded
left inverse is used, including when the image has positive codimension. -/
theorem exists_compact_immersed_hausdorff_measure_bounds
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f : E → F) (g : F → E) {K : Set E} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x)
    (hg : ∀ y ∈ f '' K, ContDiffAt ℝ 1 g y)
    (hleft : LeftInvOn g f K) :
    ∃ C D : ℝ≥0, 0 < C ∧ 0 < D ∧
      (μ.restrict K).map f ≤ (C : ℝ≥0∞) •
        (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F).restrict (f '' K) ∧
      (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F).restrict (f '' K) ≤
        (D : ℝ≥0∞) • (μ.restrict K).map f := by
  have hfcont : ContinuousOn f K := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  obtain ⟨Lf, hLf⟩ := exists_lipschitzOn_compact_of_actual_germs f hK hf
  obtain ⟨Lg, hLg⟩ := exists_lipschitzOn_compact_of_actual_germs g
    (hK.image_of_continuousOn hfcont) hg
  obtain ⟨a, b, _, _, hcompare⟩ := exists_haar_hausdorff_pushforward_factors (F := F) μ
  obtain ⟨hpush, harea⟩ := hcompare Lf Lg f g K hK.measurableSet hleft hLf hLg
  refine ⟨1 + a * Lg ^ Module.finrank ℝ E, 1 + b * Lf ^ Module.finrank ℝ E,
    by positivity, by positivity, hpush.trans ?_, harea.trans ?_⟩
  · intro A
    simp only [Measure.smul_apply, smul_eq_mul]
    have hC : (a : ℝ≥0∞) * (Lg : ℝ≥0∞) ^ Module.finrank ℝ E ≤
        ((1 + a * Lg ^ Module.finrank ℝ E : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_one]
      exact le_add_of_nonneg_left zero_le
    exact mul_le_mul_of_nonneg_right hC zero_le
  · intro A
    simp only [Measure.smul_apply, smul_eq_mul]
    have hD : (b : ℝ≥0∞) * (Lf : ℝ≥0∞) ^ Module.finrank ℝ E ≤
        ((1 + b * Lf ^ Module.finrank ℝ E : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_one]
      exact le_add_of_nonneg_left zero_le
    exact mul_le_mul_of_nonneg_right hD zero_le

/-- A nonnegative continuous density on the same compact source yields a
one-sided bound for its actual pushforward by intrinsic image measure.
No positive lower density bound is asserted or needed for this direction. -/
theorem exists_compact_immersed_weighted_hausdorff_bound
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f : E → F) (g : F → E) {K : Set E} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x)
    (hg : ∀ y ∈ f '' K, ContDiffAt ℝ 1 g y)
    (hleft : LeftInvOn g f K)
    (ρ : E → ℝ≥0) (hρ : ContinuousOn ρ K) :
    ∃ C : ℝ≥0, 0 < C ∧
      ((μ.restrict K).withDensity (fun x => (ρ x : ℝ≥0∞))).map f ≤
        (C : ℝ≥0∞) •
          (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F).restrict (f '' K) := by
  obtain ⟨C, _, _, _, hmap, _⟩ :=
    exists_compact_immersed_hausdorff_measure_bounds μ f g hK hf hg hleft
  obtain ⟨D, hD⟩ := hK.bddAbove_image hρ
  have hfcont : ContinuousOn f K := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hfmeas : AEMeasurable f (μ.restrict K) := hfcont.aemeasurable hK.measurableSet
  have hρD : (fun x => (ρ x : ℝ≥0∞)) ≤ᵐ[μ.restrict K] (fun _ => (D : ℝ≥0∞)) :=
    ae_restrict_of_forall_mem hK.measurableSet
      (fun x hx => ENNReal.coe_le_coe.mpr (hD (mem_image_of_mem ρ hx)))
  have hweighted := map_withDensity_le_of_map_le_smul (μ.restrict K)
    ((Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F).restrict (f '' K))
    f hfmeas (fun x => (ρ x : ℝ≥0∞)) D hρD hmap
  refine ⟨1 + D * C, by positivity, hweighted.trans ?_⟩
  intro A
  simp only [Measure.smul_apply, smul_eq_mul]
  have hC : (D : ℝ≥0∞) * (C : ℝ≥0∞) ≤ ((1 + D * C : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_one]
    exact le_add_of_nonneg_left zero_le
  exact mul_le_mul_of_nonneg_right hC zero_le

end CriticalEmbedding.NewBatch07.Sublevel
