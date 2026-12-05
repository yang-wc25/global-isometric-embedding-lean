import CriticalEmbedding.NewBatch09.Normal.ProjectedNormalStrain

/-!
# Normal strain paid by the same genuine initial shape radius

The radius is produced by the original finite initial-shape theorem for
one fixed smooth immersion. It is chosen before every later normal field.
The open normality germ and compact material observation sets are distinct.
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

private local instance mapNorm : NormedAddCommGroup (E n →L[ℝ] E N) := inferInstance
private local instance mapSpace : NormedSpace ℝ (E n →L[ℝ] E N) := inferInstance
private local instance hessNorm : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E N) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance hessSpace : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E N) := inferInstance
private local instance dualNorm : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance

/-- The existing radius for one actual immersion pays the full normal mixed
tensor at every required finite order, for every later normal field. -/
theorem exists_finite_native_initial_normal_strain_radius {ι : Type*} [Finite ι]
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
      ∀ k ≤ J, ∀ Z : E n → E N, ContDiffOn ℝ (max 1 k : ℕ) Z O →
        (∀ z ∈ O, Z z ∈
          (LinearMap.range (fderiv ℝ
            (nativePosition (F ∘ ((e i).symm : E n → M)) c s) z).toLinearMap)ᗮ) →
        ‖iteratedFDeriv ℝ k
          (normalMixedTensor (nativePosition (F ∘ ((e i).symm : E n → M)) c s) Z) y‖ / μ ≤
          2 * ε * ∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) *
            ‖iteratedFDeriv ℝ d Z y‖ := by
  obtain ⟨s₀, hs₀, hshape⟩ :=
    exists_finite_native_initial_shape_radius F hF hi e he K hK hKe μ ε hμ hε J
  refine ⟨s₀, hs₀, ?_⟩
  intro i s hs c y hy O hO hOy hOe k hk Z hZ hn
  let f := nativePosition (F ∘ ((e i).symm : E n → M)) c s
  have hcoord : ContDiffOn ℝ ∞ (F ∘ ((e i).symm : E n → M)) (e i).target :=
    (hF.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (he i))).contDiffOn
  have ha : ContDiff ℝ ∞ (fun z : E n => c + (s : ℝ) • z) := by fun_prop
  have hf : ContDiffOn ℝ ∞ f O := by
    apply (((hcoord.comp ha.contDiffOn hOe).sub
        (contDiffOn_const : ContDiffOn ℝ ∞
          (fun _ : E n => (F ∘ ((e i).symm : E n → M)) c) O)).const_smul (s : ℝ)⁻¹).congr
    intro z _hz
    rfl
  have hII : ContDiffOn ℝ ∞ (nativeSecondFormArray f) O :=
    contDiffOn_nativeSecondFormArray_of_immersion F hF hi (e i) (he i) c s O hOe
  have hbound := normalMixedTensor_projected_jet_le f Z hO k
    (hf.of_le (by norm_num)) hZ (hII.of_le (by simp)) hn hOy
  apply (div_le_iff₀ hμ).2
  calc
    _ ≤ 2 * ∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) *
        ‖iteratedFDeriv ℝ d Z y‖ *
        ‖iteratedFDeriv ℝ (k - d) (nativeSecondFormArray f) y‖ := hbound
    _ ≤ 2 * ∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) *
        ‖iteratedFDeriv ℝ d Z y‖ * (ε * μ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      apply Finset.sum_le_sum
      intro d _hd
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      exact (div_le_iff₀ hμ).mp (hshape i s hs c y hy (k - d) ((Nat.sub_le k d).trans hk))
    _ = 2 * ((∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) *
        ‖iteratedFDeriv ℝ d Z y‖) * (ε * μ)) := by rw [Finset.sum_mul]
    _ = _ := by ring

end CriticalEmbedding.NewBatch09
