import CriticalEmbedding.Stress.KernelPersistence

/-!
# Kernel bounds for an operator defined only near zero coupling

Only continuity on a neighborhood of zero is required. Values assigned
outside that neighborhood play no role. This permits the actual row family
whose coordinate inverse is guaranteed only on the manuscript's small
coupling interval, without assuming a globally continuous extension.
-/

open Set Filter
open scoped Topology

namespace CriticalEmbedding.Stress

variable {K S T E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common positive interval preserves the bound on the actual held
kernel when the row and score families are continuous only near zero. -/
theorem exists_kernel_floor_interval_of_continuousOn
    (U : Set ℝ) (hU : U ∈ 𝓝 (0 : ℝ))
    (B : ℝ × K → S →L[ℝ] T) (D : ℝ × K → S →L[ℝ] E)
    (hB : ContinuousOn B (U ×ˢ (univ : Set K)))
    (hD : ContinuousOn D (U ×ˢ (univ : Set K)))
    (κ : ℝ) (hκ : 0 < κ)
    (h₀ : ∀ k v, B (0, k) v = 0 → κ * ‖v‖ ^ 2 ≤ ‖D (0, k) v‖ ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ →
      ε ∈ U ∧ ∀ k v, B (ε, k) v = 0 →
        (κ / 2) * ‖v‖ ^ 2 ≤ ‖D (ε, k) v‖ ^ 2 := by
  have hzero : (0 : ℝ) ∈ U := mem_of_mem_nhds hU
  let lift : U × K → ℝ × K := fun z => (z.1.val, z.2)
  have hlift : Continuous lift :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hin (z : U × K) : lift z ∈ U ×ˢ (univ : Set K) :=
    ⟨z.1.property, mem_univ z.2⟩
  have hBU : Continuous (B ∘ lift) := hB.comp_continuous hlift hin
  have hDU : Continuous (D ∘ lift) := hD.comp_continuous hlift hin
  have h := kernel_norm_floor_persists (B ∘ lift) (D ∘ lift) hBU hDU
    (⟨0, hzero⟩ : U) κ hκ h₀
  obtain ⟨r, hr, hgood⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨min r a, lt_min hr ha, ?_⟩
  intro ε hε
  have hεr : |ε| < r := hε.trans_le (min_le_left _ _)
  have hεa : |ε| < a := hε.trans_le (min_le_right _ _)
  have hεU : ε ∈ U := hball (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hεa)
  refine ⟨hεU, ?_⟩
  have hdist : dist (⟨ε, hεU⟩ : U) (⟨0, hzero⟩ : U) < r := by
    simpa only [Subtype.dist_eq, Real.dist_eq, sub_zero] using hεr
  exact hgood hdist

#print axioms exists_kernel_floor_interval_of_continuousOn

end CriticalEmbedding.Stress
