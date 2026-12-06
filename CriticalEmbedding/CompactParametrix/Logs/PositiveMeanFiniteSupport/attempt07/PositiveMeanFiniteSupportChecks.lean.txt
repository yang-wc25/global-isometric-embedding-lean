import CriticalEmbedding.CompactParametrix.PositiveMeanFiniteSupport
import GlobalEmbedding.Paper.FinitePositiveSpanStability
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.NormNum

namespace CriticalEmbedding.CompactParametrix

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private noncomputable abbrev coin : Measure Bool := uniformOn Set.univ

private noncomputable def signReading (ω : Bool) : ℝ := if ω then 1 else -1

private theorem coin_singleton (ω : Bool) : coin {ω} = (1 : ℝ≥0∞) / 2 := by
  change uniformOn Set.univ {ω} = _
  rw [uniformOn_univ]
  norm_num [Measure.count_singleton, Fintype.card_bool]

private theorem coin_open_pos : Measure.IsOpenPosMeasure coin := by
  refine ⟨fun U _ ⟨ω, hω⟩ => ?_⟩
  have hpos : 0 < coin {ω} := by
    rw [coin_singleton]
    exact ENNReal.div_pos_iff.mpr ⟨one_ne_zero, ENNReal.ofNat_ne_top⟩
  exact (hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hω))).ne'

-- The opposite readings force both actual outcomes into the very same finite set.
example : ∃ s : Finset Bool, false ∈ s ∧ true ∈ s ∧
    ∀ ξ : ℝ, ξ ≠ 0 → ∃ ω ∈ s, 0 < inner ℝ ξ (signReading ω) := by
  let : Measure.IsOpenPosMeasure coin := coin_open_pos
  have hint : Integrable signReading coin := Integrable.of_finite
  have hmean : (∫ ω, signReading ω ∂coin) = 0 := by
    rw [integral_fintype hint, Fintype.sum_bool]
    simp only [measureReal_def, coin_singleton]
    norm_num [signReading, smul_eq_mul]
  have hspan : Submodule.span ℝ (Set.range signReading) = ⊤ := by
    apply top_unique
    intro x _
    have hone : (1 : ℝ) ∈ Submodule.span ℝ (Set.range signReading) :=
      Submodule.subset_span ⟨true, rfl⟩
    simpa only [smul_eq_mul, mul_one] using
      (Submodule.span ℝ (Set.range signReading)).smul_mem x hone
  obtain ⟨s, _, hs⟩ := exists_finset_positive_inner_of_integral_eq_zero
    coin signReading continuous_of_discreteTopology hint hmean hspan
  refine ⟨s, ?_, ?_, hs⟩
  · obtain ⟨ω, hω, hreading⟩ := hs (-1) (by norm_num)
    cases ω with
    | false => exact hω
    | true => norm_num [Real.inner_apply, signReading] at hreading
  · obtain ⟨ω, hω, hreading⟩ := hs 1 one_ne_zero
    cases ω with
    | false => norm_num [Real.inner_apply, signReading] at hreading
    | true => exact hω

private abbrev ZeroTarget := ↥(⊥ : Submodule ℝ ℝ)

-- Even when there are no nonzero directions, the producer returns an actual sample.
example : ∃ s : Finset Bool, s.Nonempty ∧
    ∀ ξ : ZeroTarget, ξ ≠ 0 → ∃ ω ∈ s, 0 < inner ℝ ξ (0 : ZeroTarget) := by
  let : Measure.IsOpenPosMeasure coin := coin_open_pos
  apply exists_finset_positive_inner_of_integral_eq_zero coin
    (fun _ : Bool => (0 : ZeroTarget)) continuous_const (integrable_const _) (by simp)
  apply top_unique
  intro x _
  rw [Subsingleton.elim x 0]
  exact Submodule.zero_mem _

-- A common perturbation tolerance and a ball in the convex hull for the returned subtype.
example {Ω E : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    (b : Ω → E) (hb : Continuous b) (hint : Integrable b μ)
    (hmean : (∫ ω, b ω ∂μ) = 0) (hspan : Submodule.span ℝ (Set.range b) = ⊤) :
    ∃ s : Finset Ω, s.Nonempty ∧ ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧
      ∀ w : ↥s → E, (∀ i, ‖w i - b i.val‖ ≤ ε) →
        (∀ ξ : E, ‖ξ‖ = 1 → ∃ i, r ≤ inner ℝ ξ (w i)) ∧
        Metric.closedBall (0 : E) r ⊆ convexHull ℝ (Set.range w) := by
  obtain ⟨s, hs, hreading⟩ :=
    exists_finset_positive_inner_of_integral_eq_zero μ b hb hint hmean hspan
  let : Nonempty ↥s := hs.coe_sort
  refine ⟨s, hs, GlobalEmbedding.Paper.finite_positive_span_stable (fun i : ↥s => b i.val) ?_⟩
  intro ξ hξ
  obtain ⟨ω, hω, hpos⟩ := hreading ξ hξ
  exact ⟨⟨ω, hω⟩, hpos⟩

#check @CriticalEmbedding.CompactParametrix.exists_finset_positive_inner_of_integral_eq_zero
#print axioms CriticalEmbedding.CompactParametrix.exists_finset_positive_inner_of_integral_eq_zero

end CriticalEmbedding.CompactParametrix
