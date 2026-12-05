import CriticalEmbedding.NewBatch07.Sublevel.InverseChartMeasure
import CriticalEmbedding.NewBatch07.Sublevel.UniformInverseLipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity

/-!
# Common measure bounds for a compact family of inverse charts

The inverse family supplies one Lipschitz constant on the actual compact
graph. Combining it with the Haar normalization gives a single bound for
all forward pushforwards. A sampling density continuous on the same compact
product has one finite upper bound that applies to every parameter.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Joint inverse germs on the actual compact graph and guarded left-inverse
identities give one finite positive bound on the family's pushforwards. -/
theorem exists_uniform_inverse_family_measure_bound
    (μ : Measure E) (ν : Measure F) [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {Q : Set P} {K : Set E} (hQ : IsCompact Q) (hK : IsCompact K)
    (f : P × E → F) (hf : ContinuousOn f (Q ×ˢ K)) (G : P × F → E)
    (hG : ∀ p ∈ Q, ∀ x ∈ K, ContDiffAt ℝ 1 G (p, f (p, x)))
    (hleft : ∀ p ∈ Q, ∀ x ∈ K, G (p, f (p, x)) = x) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ p ∈ Q,
      (μ.restrict K).map (fun x => f (p, x)) ≤ (C : ℝ≥0∞) • ν := by
  obtain ⟨κ, _, hκ⟩ := exists_inverse_map_haar_factor μ ν hdim
  obtain ⟨L, hL⟩ := exists_uniform_inverse_lipschitz_on_compact_images hQ hK f hf G hG
  let C : ℝ≥0 := 1 + κ * L ^ Module.finrank ℝ E
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro p hp
  have hs : ContinuousOn (fun x => f (p, x)) K :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => show (p, x) ∈ Q ×ˢ K from ⟨hp, hx⟩)
  have hmap := hκ L (fun x => f (p, x)) (fun y => G (p, y)) K hK.measurableSet
    (hs.aemeasurable hK.measurableSet) (fun x hx => hleft p hp x hx) (hL p hp)
  refine hmap.trans ?_
  intro A
  simp only [Measure.smul_apply, smul_eq_mul]
  have hC : (κ : ℝ≥0∞) * (L : ℝ≥0∞) ^ Module.finrank ℝ E ≤ (C : ℝ≥0∞) := by
    dsimp [C]
    exact le_add_of_nonneg_left zero_le
  exact mul_le_mul_of_nonneg_right hC zero_le

/-- Weight all sources by the same given density family on the compact
guard. Both the Haar factor and the bound on the density are uniform in
the parameter, including when the density vanishes. -/
theorem exists_uniform_inverse_family_weighted_measure_bound
    (μ : Measure E) (ν : Measure F) [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {Q : Set P} {K : Set E} (hQ : IsCompact Q) (hK : IsCompact K)
    (f : P × E → F) (hf : ContinuousOn f (Q ×ˢ K)) (G : P × F → E)
    (hG : ∀ p ∈ Q, ∀ x ∈ K, ContDiffAt ℝ 1 G (p, f (p, x)))
    (hleft : ∀ p ∈ Q, ∀ x ∈ K, G (p, f (p, x)) = x)
    (ρ : P × E → ℝ≥0) (hρ : ContinuousOn ρ (Q ×ˢ K)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ p ∈ Q,
      ((μ.restrict K).withDensity (fun x => (ρ (p, x) : ℝ≥0∞))).map
        (fun x => f (p, x)) ≤ (C : ℝ≥0∞) • ν := by
  obtain ⟨C, _, hmap⟩ :=
    exists_uniform_inverse_family_measure_bound μ ν hdim hQ hK f hf G hG hleft
  obtain ⟨D, hD⟩ := (hQ.prod hK).bddAbove_image hρ
  refine ⟨1 + D * C, by positivity, ?_⟩
  intro p hp
  have hs : ContinuousOn (fun x => f (p, x)) K :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => show (p, x) ∈ Q ×ˢ K from ⟨hp, hx⟩)
  have hbound : (fun x => (ρ (p, x) : ℝ≥0∞)) ≤ᵐ[μ.restrict K] (fun _ => (D : ℝ≥0∞)) :=
    ae_restrict_of_forall_mem hK.measurableSet fun x hx =>
      ENNReal.coe_le_coe.mpr (hD (mem_image_of_mem ρ (show (p, x) ∈ Q ×ˢ K from ⟨hp, hx⟩)))
  have hweighted := map_withDensity_le_of_map_le_smul (μ.restrict K) ν (fun x => f (p, x))
    (hs.aemeasurable hK.measurableSet) (fun x => (ρ (p, x) : ℝ≥0∞)) D hbound (hmap p hp)
  refine hweighted.trans ?_
  intro A
  simp only [Measure.smul_apply, smul_eq_mul]
  have hC : (D : ℝ≥0∞) * (C : ℝ≥0∞) ≤ ((1 + D * C : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_one]
    exact le_add_of_nonneg_left zero_le
  exact mul_le_mul_of_nonneg_right hC zero_le

end CriticalEmbedding.NewBatch07.Sublevel
