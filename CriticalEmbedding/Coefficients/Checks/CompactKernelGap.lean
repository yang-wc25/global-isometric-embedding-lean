import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-! Compact positivity on the unit vectors in the kernels of a continuous family. -/

namespace CriticalEmbedding.Coefficients.Phase1Check

open Set Metric

/-- A continuous quadratic evaluation that is positive off zero in each kernel has a
uniform lower bound there on a compact parameter set. Kernel ranks may vary. -/
theorem compactKernelGap {P E F : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Set P) (hK : IsCompact K)
    (B : P → E →L[ℝ] F) (G : P → E →L[ℝ] E)
    (hB : ContinuousOn B K) (hG : ContinuousOn G K)
    (hpos : ∀ p ∈ K, ∀ v : E, B p v = 0 → v ≠ 0 → 0 < inner ℝ v (G p v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ K, ∀ v : E,
      B p v = 0 → c * ‖v‖ ^ 2 ≤ inner ℝ v (G p v) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set (K × E) :=
    (univ ×ˢ sphere (0 : E) 1) ∩ {z | B z.1.val z.2 = 0}
  let evaluation : K × E → ℝ := fun z => inner ℝ z.2 (G z.1.val z.2)
  have hBc : Continuous (fun p : K => B p.val) := hB.domRestrict
  have hGc : Continuous (fun p : K => G p.val) := hG.domRestrict
  have hzero : IsClosed {z : K × E | B z.1.val z.2 = 0} :=
    isClosed_eq ((hBc.comp continuous_fst).clm_apply continuous_snd) continuous_const
  have hSc : IsCompact S :=
    (isCompact_univ.prod (isCompact_sphere (0 : E) 1)).inter_right hzero
  have hcontinuous : Continuous evaluation :=
    continuous_snd.inner ((hGc.comp continuous_fst).clm_apply continuous_snd)
  have hpositive (z : K × E) (hz : z ∈ S) : 0 < evaluation z := by
    have hunit : ‖z.2‖ = 1 := mem_sphere_zero_iff_norm.mp hz.1.2
    apply hpos z.1.val z.1.property z.2 hz.2
    intro he
    simp [he] at hunit
  obtain ⟨c, hc, hfloor⟩ := hSc.exists_forall_le' hcontinuous.continuousOn hpositive
  refine ⟨c, hc, ?_⟩
  intro p hp v hv
  by_cases hv0 : v = 0
  · simp [hv0]
  let u : E := ‖v‖⁻¹ • v
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  have hu : ‖u‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ hn]
  have hBu : B p u = 0 := by simp [u, hv]
  have hmem : ((⟨p, hp⟩ : K), u) ∈ S :=
    ⟨⟨mem_univ _, mem_sphere_zero_iff_norm.mpr hu⟩, hBu⟩
  have hcu : c ≤ inner ℝ u (G p u) := hfloor _ hmem
  have hscale : ‖v‖ • u = v := by
    change ‖v‖ • (‖v‖⁻¹ • v) = v
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have scaleEvaluation (A : E →L[ℝ] E) (x : E) (t : ℝ) :
      inner ℝ x (A x) * t ^ 2 = inner ℝ (t • x) (A (t • x)) := by
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right, pow_two]
    ac_rfl
  calc
    c * ‖v‖ ^ 2 ≤ inner ℝ u (G p u) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcu (sq_nonneg _)
    _ = inner ℝ (‖v‖ • u) (G p (‖v‖ • u)) := scaleEvaluation (G p) u ‖v‖
    _ = inner ℝ v (G p v) := by rw [hscale]

#print axioms compactKernelGap

end CriticalEmbedding.Coefficients.Phase1Check
