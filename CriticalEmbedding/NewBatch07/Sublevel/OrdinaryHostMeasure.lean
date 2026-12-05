import CriticalEmbedding.NewBatch01.ActualHosts.OrdinaryImmersion
import CriticalEmbedding.NewBatch07.Sublevel.CompactImmersedMeasure

/-!
# Intrinsic area of the ordinary Schur chart

The ordinary pivot chart and its ambient coordinate readout are the two
maps supplied by the Schur construction. Their regularity and guarded
inverse identity compare the parameter Haar measure with Hausdorff measure
of the parameter dimension on the image of the given compact guard.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open Set MeasureTheory CriticalEmbedding.NewBatch01 CriticalEmbedding.Coefficients.Continuation
open scoped Matrix.Norms.Frobenius NNReal ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {k r : ℕ}
    (H : OpenPartialHomeomorph E (Matrix (Fin r) (Fin r) ℝ × F))
    (S : E → Matrix (Fin r) (Fin r) ℝ) (hfirst : ∀ x, (H x).1 = S x)
    (row col : Fin k ⊕ Fin 2 ≃ Fin r) (seed : {x : E // (S x).rank = k})
    (hH : AnalyticOnNhd ℝ H H.source) (hH' : AnalyticOnNhd ℝ H.symm H.target)

include hH hH'

private theorem ordinary_chart_germs_on_guard {K : Set (RectPivotData k 2 2 × F)}
    (hKS : K ⊆ (ordinaryImmersionChart H S hfirst row col seed).source) :
    let e := ordinaryImmersionChart H S hfirst row col seed
    let σ := fun u => (e u).val
    let Ψ := ordinaryImmersionRead H row col
    (∀ u ∈ K, ContDiffAt ℝ 1 σ u) ∧
      (∀ y ∈ σ '' K, ContDiffAt ℝ 1 Ψ y) ∧ LeftInvOn Ψ σ K := by
  let e := ordinaryImmersionChart H S hfirst row col seed
  let σ := fun u => (e u).val
  let Ψ := ordinaryImmersionRead H row col
  have h := ordinaryImmersionChart_split_derivative H S hfirst row col seed hH hH'
  have hσ : AnalyticOnNhd ℝ σ e.source := fun u hu => (h u hu).2.1
  have hsmooth : ContDiffOn ℝ 1 σ e.source := hσ.contDiffOn e.open_source.uniqueDiffOn
  change (∀ u ∈ K, ContDiffAt ℝ 1 σ u) ∧
    (∀ y ∈ σ '' K, ContDiffAt ℝ 1 Ψ y) ∧ LeftInvOn Ψ σ K
  refine ⟨fun u hu => hsmooth.contDiffAt (e.open_source.mem_nhds (hKS hu)), ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (h u (hKS hu)).2.2.1.contDiffAt
  · intro u hu
    exact (h u (hKS hu)).2.2.2.1.eq_of_nhds

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-- The actual ordinary parametrization pushes Haar measure on its compact
guard to a measure comparable in both directions with intrinsic area. -/
theorem ordinaryImmersionChart_hausdorff_bounds
    (μ : Measure (RectPivotData k 2 2 × F)) [Measure.IsAddHaarMeasure μ]
    (K : Set (RectPivotData k 2 2 × F)) (hK : IsCompact K)
    (hKS : K ⊆ (ordinaryImmersionChart H S hfirst row col seed).source) :
    let σ := fun u => ((ordinaryImmersionChart H S hfirst row col seed) u).val
    let area := (Measure.hausdorffMeasure
      (Module.finrank ℝ (RectPivotData k 2 2 × F) : ℝ) : Measure E).restrict (σ '' K)
    ∃ C D : ℝ≥0, 0 < C ∧ 0 < D ∧
      (μ.restrict K).map σ ≤ (C : ℝ≥0∞) • area ∧
      area ≤ (D : ℝ≥0∞) • (μ.restrict K).map σ := by
  obtain ⟨hf, hg, hleft⟩ := ordinary_chart_germs_on_guard H S hfirst row col seed hH hH' hKS
  exact exists_compact_immersed_hausdorff_measure_bounds μ _ _ hK hf hg hleft

/-- A nonnegative density continuous on the same guard yields an upper
intrinsic-area bound for its pushforward through the same ordinary chart. -/
theorem ordinaryImmersionChart_weighted_hausdorff_bound
    (μ : Measure (RectPivotData k 2 2 × F)) [Measure.IsAddHaarMeasure μ]
    (K : Set (RectPivotData k 2 2 × F)) (hK : IsCompact K)
    (hKS : K ⊆ (ordinaryImmersionChart H S hfirst row col seed).source)
    (ρ : RectPivotData k 2 2 × F → ℝ≥0) (hρ : ContinuousOn ρ K) :
    let σ := fun u => ((ordinaryImmersionChart H S hfirst row col seed) u).val
    ∃ C : ℝ≥0, 0 < C ∧
      ((μ.restrict K).withDensity (fun u => (ρ u : ℝ≥0∞))).map σ ≤ (C : ℝ≥0∞) •
        (Measure.hausdorffMeasure
          (Module.finrank ℝ (RectPivotData k 2 2 × F) : ℝ) : Measure E).restrict (σ '' K) := by
  obtain ⟨hf, hg, hleft⟩ := ordinary_chart_germs_on_guard H S hfirst row col seed hH hH' hKS
  exact exists_compact_immersed_weighted_hausdorff_bound μ _ _ hK hf hg hleft ρ hρ

end CriticalEmbedding.NewBatch07.Sublevel
