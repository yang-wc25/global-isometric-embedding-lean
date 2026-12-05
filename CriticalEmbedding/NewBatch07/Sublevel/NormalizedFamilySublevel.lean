import CriticalEmbedding.NewBatch07.Sublevel.ContinuousParameterSublevel
import CriticalEmbedding.NewBatch07.Sublevel.PositiveMultiplierSublevel
import CriticalEmbedding.NewBatch07.Sublevel.WeightedSublevel

/-!
# Uniform estimates for a normalized signal sampled with a density

The multiplier acts on the signal inside the sublevel set. The sampling
density acts on the measure of that set. Compactness provides a positive
lower bound for the multiplier and a finite upper bound for the density.
-/

open Filter Set MeasureTheory Measure
open scoped Topology ContDiff ENNReal NNReal

namespace CriticalEmbedding.NewBatch07.Sublevel

/-- For each guarded parameter, sample the same normalized angular signal
using that parameter's density. There is one power estimate for all these
parameters; the exponent comes from the original analytic angular germs. -/
theorem exists_normalized_family_sublevel_bound
    {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] {P₀ : Set P} {K : Set E} {U : Set (P × E)}
    (hP : IsCompact P₀) (hK : IsCompact K) (hU : IsOpen U) (hcover : P₀ ×ˢ K ⊆ U)
    {f : P × E → ℝ}
    (hslice : ∀ z ∈ U, ContDiffAt ℝ ∞ (fun y => f (z.1, y)) z.2)
    (hjets : ∀ (a : ℕ) (e : E), ContinuousOn (fun z : P × E =>
      iteratedDeriv a (fun t : ℝ => f (z.1, z.2 + t • e)) 0) U)
    (ha : ∀ p ∈ P₀, ∀ x ∈ K, AnalyticAt ℝ (fun y => f (p, y)) x)
    (hn : ∀ p ∈ P₀, ∀ x ∈ K, ¬ ∀ᶠ y in 𝓝 x, f (p, y) = 0)
    (ρ : P × E → ℝ) (hρ : ContinuousOn ρ (P₀ ×ˢ K)) (hpos : ∀ z ∈ P₀ ×ˢ K, 0 < ρ z)
    (w : P × E → ℝ≥0) (hw : ContinuousOn w (P₀ ×ˢ K)) :
    ∃ (C ε : ℝ) (A : ℕ), 0 < C ∧ 0 < ε ∧ 0 < A ∧
      ∀ p ∈ P₀, ∀ t : ℝ, 0 < t → t < ε →
        (μ.withDensity (fun x => (w (p, x) : ℝ≥0∞))) {x ∈ K | |ρ (p, x) * f (p, x)| ≤ t} ≤
          ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  obtain ⟨C, ε, A, hC, hε, hA, hraw⟩ := exists_uniform_sublevel_of_continuous_angular_jets_on_open_host
    μ hP hK hU hcover hslice hjets ha hn
  let β := (A : ℝ)⁻¹
  obtain ⟨m, _, _, hcoef, hcut, hscaled⟩ := positive_multiplier_sublevel_bound
    μ P₀ K hP hK ρ hρ hpos (fun p x => f (p, x)) hC hε hraw
  obtain ⟨D, _, hweighted⟩ := exists_compact_density_sublevel_factor μ hP hK hw
  let coeff := (D : ℝ) * (C * m ^ (-β))
  have hnonneg : 0 ≤ coeff := mul_nonneg D.2 hcoef.le
  refine ⟨coeff + 1, m * ε, A, add_pos_of_nonneg_of_pos hnonneg zero_lt_one, hcut, hA, ?_⟩
  intro p hp t ht hsmall
  have h := hweighted (fun p x => ρ (p, x) * f (p, x)) (C * m ^ (-β)) β (m * ε)
    hscaled p hp t ht hsmall
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (show coeff ≤ coeff + 1 from le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg ht.le β)))

end CriticalEmbedding.NewBatch07.Sublevel
