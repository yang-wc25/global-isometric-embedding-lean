import CriticalEmbedding.NewBatch09.Normal.InitialShapeStrain
import Mathlib.Data.Nat.Choose.Sum

/-!
# The same initial radius pays a weighted normal displacement

The radius is selected before the displacement's positive material scale,
budget and derivatives. The observation point retains its compact guard.
-/

noncomputable section
set_option autoImplicit false

open Manifold Bundle Set GlobalEmbedding.Paper
open scoped ContDiff BigOperators

namespace CriticalEmbedding.NewBatch09

open Installation

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]

private local instance dualNorm : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance

/-- After the genuine initial radius has been selected, every actual normal
field with the stated material-scale jet budget has the claimed strain bound.
The compact set constrains the observation point, not the whole open germ. -/
theorem exists_finite_native_initial_weighted_normal_strain_radius {ι : Type*} [Finite ι]
    (F : M → E N) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) F x))
    (e : ι → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i))
    (hKe : ∀ i, K i ⊆ (e i).target)
    (μ ε : ℝ) (hμ : 0 < μ) (hε : 0 < ε) (J : ℕ) :
    ∃ s₀ > (0 : ℝ), ∀ i, ∀ (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ s₀ →
      ∀ c y : E n, c + (s : ℝ) • y ∈ K i →
      ∀ (O : Set (E n)), IsOpen O → y ∈ O →
        MapsTo (fun z : E n => c + (s : ℝ) • z) O (e i).target →
      ∀ (δ : {r : ℝ // 0 < r}), (δ : ℝ) ≤ 1 →
      ∀ (B : ℝ) (Z : E n → E N), ContDiffOn ℝ (max 1 J : ℕ) Z O →
        (∀ z ∈ O, Z z ∈
          (LinearMap.range (fderiv ℝ
            (nativePosition (F ∘ ((e i).symm : E n → M)) c s) z).toLinearMap)ᗮ) →
        WeightedJetBound J δ O Z B →
      ∀ k ≤ J,
        (δ : ℝ)^k * ‖iteratedFDeriv ℝ k
          (normalMixedTensor (nativePosition (F ∘ ((e i).symm : E n → M)) c s) Z) y‖ / μ ≤
          (2 : ℝ)^(k + 1) * ε * B := by
  obtain ⟨s₀, hs₀, hstrain⟩ :=
    exists_finite_native_initial_normal_strain_radius F hF hi e he K hK hKe μ ε hμ hε J
  refine ⟨s₀, hs₀, ?_⟩
  intro i s hs c y hy O hO hOy hOe δ hδ B Z hZ hn hB k hk
  have hNk : ContDiffOn ℝ (max 1 k : ℕ) Z O :=
    hZ.of_le (by exact_mod_cast (max_le_max (le_refl 1) hk))
  have hbound := hstrain i s hs c y hy O hO hOy hOe k hk Z hNk hn
  have hsum : (∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ)) = (2 : ℝ)^k := by
    exact_mod_cast Nat.sum_range_choose k
  calc
    _ = (δ : ℝ)^k * (‖iteratedFDeriv ℝ k
        (normalMixedTensor (nativePosition (F ∘ ((e i).symm : E n → M)) c s) Z) y‖ / μ) := by ring
    _ ≤ (δ : ℝ)^k * (2 * ε * ∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) *
        ‖iteratedFDeriv ℝ d Z y‖) :=
      mul_le_mul_of_nonneg_left hbound (pow_nonneg δ.property.le k)
    _ = (2 * ε) * ∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) *
        ((δ : ℝ)^k * ‖iteratedFDeriv ℝ d Z y‖) := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro d _hd
      ring
    _ ≤ (2 * ε) * ∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) * B := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hε.le)
      apply Finset.sum_le_sum
      intro d hd
      have hdk : d ≤ k := by
        have := Finset.mem_range.mp hd
        omega
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one δ.property.le hδ hdk) (norm_nonneg _)).trans
          (hB.2 d (hdk.trans hk) y hOy)
    _ = (2 * ε) * ((2 : ℝ)^k * B) := by rw [← Finset.sum_mul, hsum]
    _ = (2 : ℝ)^(k + 1) * ε * B := by rw [pow_succ]; ring

end CriticalEmbedding.NewBatch09
