import CriticalEmbedding.NewBatch07.Sublevel.InverseChartMeasure
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity

/-!
# A compact actual inverse chart supplies its measure bound

The inverse is differentiated at points of the actual compact image. Its
local Lipschitz bounds become a single bound on that image by Mathlib's
compactness theorem. No convexity or connectedness is imposed. The forward
partial homeomorphism is used only on its source, including for measurability.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem exists_inverse_lipschitzOn_compact_image
    (e : OpenPartialHomeomorph E F) {K : Set E} (hK : IsCompact K)
    (hKS : K ⊆ e.source)
    (he : ∀ y ∈ e '' K, ContDiffAt ℝ 1 e.symm y) :
    ∃ L : ℝ≥0, LipschitzOnWith L e.symm (e '' K) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hK.image_of_continuousOn (e.continuousOn.mono hKS))
  intro y hy
  obtain ⟨L, t, ht, hLip⟩ := (he y hy).exists_lipschitzOnWith
  exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hLip⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Actual inverse C¹ germs on the compact chart image produce a finite
positive factor dominating the forward restricted pushforward. -/
theorem exists_compact_inverse_chart_bound_of_germs
    (μ : Measure E) (ν : Measure F) [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (e : OpenPartialHomeomorph E F) {K : Set E} (hK : IsCompact K)
    (hKS : K ⊆ e.source) (he : ∀ y ∈ e '' K, ContDiffAt ℝ 1 e.symm y) :
    ∃ C : ℝ≥0, 0 < C ∧ (μ.restrict K).map e ≤ (C : ℝ≥0∞) • ν := by
  obtain ⟨κ, _, hκ⟩ := exists_inverse_map_haar_factor μ ν hdim
  obtain ⟨L, hLip⟩ := exists_inverse_lipschitzOn_compact_image e hK hKS he
  have hf : AEMeasurable e (μ.restrict K) :=
    (e.continuousOn.mono hKS).aemeasurable hK.measurableSet
  have hleft : LeftInvOn e.symm e K := by
    intro x hx
    exact e.left_inv (hKS hx)
  have hmap := hκ L e e.symm K hK.measurableSet hf hleft hLip
  let C : ℝ≥0 := 1 + κ * L ^ Module.finrank ℝ E
  refine ⟨C, by dsimp [C]; positivity, hmap.trans ?_⟩
  intro A
  simp only [Measure.smul_apply, smul_eq_mul]
  have hC : (κ : ℝ≥0∞) * (L : ℝ≥0∞) ^ Module.finrank ℝ E ≤ (C : ℝ≥0∞) := by
    dsimp [C]
    exact le_add_of_nonneg_left zero_le
  exact mul_le_mul_of_nonneg_right hC zero_le

/-- C¹ regularity on the open target is a sufficient source of the actual
inverse germs. The target and the compact guard can be disconnected. -/
theorem exists_compact_inverse_chart_bound
    (μ : Measure E) (ν : Measure F) [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (e : OpenPartialHomeomorph E F) {K : Set E} (hK : IsCompact K)
    (hKS : K ⊆ e.source) (he : ContDiffOn ℝ 1 e.symm e.target) :
    ∃ C : ℝ≥0, 0 < C ∧ (μ.restrict K).map e ≤ (C : ℝ≥0∞) • ν := by
  apply exists_compact_inverse_chart_bound_of_germs μ ν hdim e hK hKS
  rintro y ⟨x, hx, rfl⟩
  have hy := e.map_source (hKS hx)
  exact (he (e x) hy).contDiffAt (e.open_target.mem_nhds hy)

/-- A continuous nonnegative density on the same compact source guard gives
a finite positive bound for the actual weighted pushforward under the same
chart. The density is allowed to vanish or be arbitrary outside the guard. -/
theorem exists_compact_inverse_chart_weighted_bound
    (μ : Measure E) (ν : Measure F) [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (e : OpenPartialHomeomorph E F) {K : Set E} (hK : IsCompact K)
    (hKS : K ⊆ e.source) (he : ContDiffOn ℝ 1 e.symm e.target)
    (ρ : E → ℝ≥0) (hρ : ContinuousOn ρ K) :
    ∃ C : ℝ≥0, 0 < C ∧
      ((μ.restrict K).withDensity (fun x => (ρ x : ℝ≥0∞))).map e ≤ (C : ℝ≥0∞) • ν := by
  obtain ⟨C, _, hmap⟩ := exists_compact_inverse_chart_bound μ ν hdim e hK hKS he
  obtain ⟨D, hD⟩ := hK.bddAbove_image hρ
  have hf : AEMeasurable e (μ.restrict K) :=
    (e.continuousOn.mono hKS).aemeasurable hK.measurableSet
  have hρD : (fun x => (ρ x : ℝ≥0∞)) ≤ᵐ[μ.restrict K] (fun _ => (D : ℝ≥0∞)) :=
    ae_restrict_of_forall_mem hK.measurableSet
      (fun x hx => ENNReal.coe_le_coe.mpr (hD (mem_image_of_mem ρ hx)))
  have hweighted := map_withDensity_le_of_map_le_smul (μ.restrict K) ν e hf
    (fun x => (ρ x : ℝ≥0∞)) D hρD hmap
  refine ⟨1 + D * C, by positivity, hweighted.trans ?_⟩
  intro A
  simp only [Measure.smul_apply, smul_eq_mul]
  have hC : (D : ℝ≥0∞) * (C : ℝ≥0∞) ≤ ((1 + D * C : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_one]
    exact le_add_of_nonneg_left zero_le
  exact mul_le_mul_of_nonneg_right hC zero_le

end CriticalEmbedding.NewBatch07.Sublevel
