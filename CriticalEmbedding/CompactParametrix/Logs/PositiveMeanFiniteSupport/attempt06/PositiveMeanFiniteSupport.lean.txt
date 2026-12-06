module

public import Mathlib.MeasureTheory.Function.L2Space

/-! Finite sets of sample points with strict positive readings in every nonzero direction. -/

public section

open MeasureTheory Metric

namespace CriticalEmbedding.CompactParametrix

/-- A centered continuous integrable map with spanning range has a single finite nonempty
set of sample points that gives a strict positive reading in every nonzero direction. -/
theorem exists_finset_positive_inner_of_integral_eq_zero
    {Ω E : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    (b : Ω → E) (hb : Continuous b) (hint : Integrable b μ)
    (hmean : (∫ ω, b ω ∂μ) = 0)
    (hspan : Submodule.span ℝ (Set.range b) = ⊤) :
    ∃ s : Finset Ω, s.Nonempty ∧
      ∀ ξ : E, ξ ≠ 0 → ∃ ω ∈ s, 0 < inner ℝ ξ (b ω) := by
  classical
  have hpositive (ξ : E) (hξ : ξ ≠ 0) : ∃ ω, 0 < inner ℝ ξ (b ω) := by
    have hnonzero : ∃ ω, inner ℝ ξ (b ω) ≠ 0 := by
      by_contra! hz
      have hker : Submodule.span ℝ (Set.range b) ≤ (innerSL ℝ ξ).toLinearMap.ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨ω, rfl⟩
        exact hz ω
      rw [hspan] at hker
      have hself : inner ℝ ξ ξ = 0 :=
        hker (show ξ ∈ (⊤ : Submodule ℝ E) from trivial)
      exact hξ (inner_self_eq_zero.mp hself)
    obtain ⟨ω₀, hω₀⟩ := hnonzero
    by_contra! hnonpos
    have hcont : Continuous (fun ω => -inner ℝ ξ (b ω)) :=
      ((innerSL ℝ ξ).continuous.comp hb).neg
    have hnegint : Integrable (fun ω => -inner ℝ ξ (b ω)) μ :=
      (Integrable.const_inner (𝕜 := ℝ) ξ hint).neg
    have hpos := integral_pos_of_integrable_nonneg_nonzero (μ := μ) (x := ω₀)
      hcont hnegint (fun ω => neg_nonneg.mpr (hnonpos ω)) (neg_ne_zero.mpr hω₀)
    have hzero : (∫ ω, -inner ℝ ξ (b ω) ∂μ) = 0 := by
      rw [integral_neg, integral_inner (𝕜 := ℝ) hint ξ, hmean, inner_zero_right, neg_zero]
    exact hpos.ne' hzero
  let U (ω : Ω) : Set E := {ξ | 0 < inner ℝ ξ (b ω)}
  have hopen (ω : Ω) : IsOpen (U ω) :=
    isOpen_lt continuous_const (continuous_id.inner (𝕜 := ℝ) continuous_const)
  have hcover : sphere (0 : E) 1 ⊆ ⋃ ω, U ω := by
    intro ξ hξ
    have hnorm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
    have hne : ξ ≠ 0 := by
      intro heq
      simp [heq] at hnorm
    obtain ⟨ω, hω⟩ := hpositive ξ hne
    exact Set.mem_iUnion.mpr ⟨ω, hω⟩
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover U hopen hcover
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  refine ⟨insert ω₀ s, ⟨ω₀, Finset.mem_insert_self _ _⟩, ?_⟩
  intro ξ hξ
  have hdir : (‖ξ‖⁻¹ : ℝ) • ξ ∈ sphere (0 : E) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hξ)
  obtain ⟨ω, hω, hreading⟩ := Set.mem_iUnion₂.mp (hs hdir)
  refine ⟨ω, Finset.mem_insert_of_mem hω, ?_⟩
  change 0 < inner ℝ ((‖ξ‖⁻¹ : ℝ) • ξ) (b ω) at hreading
  rw [real_inner_smul_left] at hreading
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hξ))).mp hreading

end CriticalEmbedding.CompactParametrix
