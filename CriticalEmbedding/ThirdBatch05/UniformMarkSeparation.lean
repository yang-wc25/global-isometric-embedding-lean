module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.Linarith

/-! # A uniform lower bound for same-parameter mark chords

In local source coordinates and a single target trivialization, a strictly
differentiable marked equation separates nearby marks at every nearby parameter
given a positive lower bound for its mark derivative at the center. This is the local
coalescence step in line 1513 of the fixed manuscript.
-/

public section

namespace CriticalEmbedding.ThirdBatch05

open scoped Topology NNReal

/-- A known lower bound for the vertical derivative yields half that bound
for same-parameter mark chords throughout a product neighborhood. -/
theorem exists_uniform_mark_chord_lower_of_bound
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P × E → F} {D : (P × E) →L[ℝ] F} {p₀ : P} {z₀ : E}
    {μ : ℝ} (hf : HasStrictFDerivAt f D (p₀, z₀)) (hμ : 0 < μ)
    (hD : ∀ v : E, μ * ‖v‖ ≤ ‖D (0, v)‖) :
    ∃ U ∈ 𝓝 p₀, ∃ V ∈ 𝓝 z₀, ∀ p ∈ U, ∀ z ∈ V, ∀ z' ∈ V,
      μ / 2 * ‖z - z'‖ ≤ ‖f (p, z) - f (p, z')‖ := by
  let ε : ℝ≥0 := ⟨μ / 2, (half_pos hμ).le⟩
  have hε : 0 < ε := half_pos hμ
  obtain ⟨S, hS, happrox⟩ := hf.approximates_deriv_on_nhds (Or.inr hε)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hS
  refine ⟨U, hU, V, hV, ?_⟩
  intro p hp z hz z' hz'
  let q := f (p, z) - f (p, z')
  let v := z - z'
  have herr : ‖q - D (0, v)‖ ≤ μ / 2 * ‖v‖ := by
    have h := happrox (p, z) (hUV ⟨hp, hz⟩) (p, z') (hUV ⟨hp, hz'⟩)
    change ‖q - D (p - p, v)‖ ≤ (μ / 2) * ‖(p - p, v)‖ at h
    simpa only [sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg v)]
      using h
  have htriangle : ‖D (0, v)‖ - ‖q‖ ≤ ‖q - D (0, v)‖ := by
    rw [norm_sub_rev q (D (0, v))]
    exact norm_sub_norm_le (D (0, v)) q
  change μ / 2 * ‖v‖ ≤ ‖q‖
  have hlower : μ * ‖v‖ ≤ ‖D (0, v)‖ := hD v
  linarith only [hlower, htriangle, herr]

end CriticalEmbedding.ThirdBatch05
