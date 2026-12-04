import CriticalEmbedding.Stress.QuantitativeKernelSurjectivity
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# A genuine adjoint floor on the actual moving held kernel

The bounded preimages of the actual stacked operator yield a quantitative
surjectivity margin. At each parameter the adjoint is formed on that
parameter's own held-kernel subtype with its inherited Hilbert norm.
-/

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace CriticalEmbedding.Stress

/-- Bounded preimages imply the correct lower bound on the adjoint. No
injectivity of the original operator is asserted. -/
theorem adjoint_floor_of_bounded_preimages {W E : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (C : W →L[ℝ] E) (L : ℝ) (hL : 0 < L)
    (hpre : ∀ y, ∃ w, C w = y ∧ ‖w‖ ≤ L * ‖y‖) :
    ∀ y, L⁻¹ * ‖y‖ ≤ ‖C.adjoint y‖ := by
  intro y
  by_cases hy : y = 0
  · simp [hy]
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨w, hw, hnorm⟩ := hpre y
  have hsq : ‖y‖ ^ 2 ≤ ‖C.adjoint y‖ * (L * ‖y‖) := by
    calc
      ‖y‖ ^ 2 = ⟪C.adjoint y, w⟫_ℝ := by
        rw [ContinuousLinearMap.adjoint_inner_left, hw, real_inner_self_eq_norm_sq]
      _ ≤ ‖C.adjoint y‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ ‖C.adjoint y‖ * (L * ‖y‖) :=
        mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
  have hlinear : ‖y‖ ≤ ‖C.adjoint y‖ * L := by nlinarith
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ hL).mpr hlinear

/-- One positive conorm works for all marks and all sufficiently close
parameters on the respective actual held kernels. There is no identification
of different kernels in the statement or proof. -/
theorem exists_uniform_moving_kernel_adjoint_floor
    {P K S H E : Type*} [TopologicalSpace P] [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (B : P × K → S →L[ℝ] H) (C : P × K → S →L[ℝ] E) (p₀ : P)
    (hB : ∀ k, ContinuousAt B (p₀, k)) (hC : ∀ k, ContinuousAt C (p₀, k))
    (h₀ : ∀ k, Function.Surjective (B (p₀, k)) ∧ Function.Surjective
      ((C (p₀, k)).toLinearMap.domRestrict (B (p₀, k)).ker)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ p in 𝓝 p₀, ∀ k (y : E),
      κ * ‖y‖ ≤ ‖((C (p, k)).comp (B (p, k)).ker.subtypeL).adjoint y‖ := by
  obtain ⟨L, hL, hpre⟩ := exists_uniform_held_kernel_preimage_bound B C p₀ hB hC h₀
  refine ⟨L⁻¹, inv_pos.mpr hL, hpre.mono ?_⟩
  intro p hp k
  apply adjoint_floor_of_bounded_preimages _ L hL
  intro y
  obtain ⟨w, hwB, hwC, hn⟩ := hp k y
  exact ⟨⟨w, hwB⟩, hwC, hn⟩

#print axioms adjoint_floor_of_bounded_preimages
#print axioms exists_uniform_moving_kernel_adjoint_floor

end CriticalEmbedding.Stress
