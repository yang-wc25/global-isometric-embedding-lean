import CriticalEmbedding.Foundations.Phase1.ManifoldKernel
import GlobalEmbedding.Paper.SmoothImmersionNormalProjection
import GlobalEmbedding.Paper.ImmersionNormalRank

open Manifold GlobalEmbedding.Paper Set
open scoped ContDiff

namespace CriticalEmbedding.Stress

variable {E H M EX HX X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] {N : ℕ}

local notation "Amb" => EuclideanSpace ℝ (Fin N)

/-- The fixed orthogonal projection onto the center normal space gives
coordinates on every nearby actual normal fiber of the pulled-back immersion. -/
theorem exists_local_referenceNormal_projection_coordinates (f : M → Amb)
    (hf : ContMDiff I 𝓘(ℝ, Amb) ∞ f)
    (hinj : ∀ m, Function.Injective (mfderiv I 𝓘(ℝ, Amb) f m))
    (a : X → M) (O : Set X) (hO : IsOpen O) (ha : ContMDiffOn IX I ∞ a O)
    (x₀ : X) (hx₀ : x₀ ∈ O) :
    let S := fun x ↦ normalSpace (I := I) f (a x)
    let ν := fun _ : X ↦ (S x₀).orthogonalProjectionOnto
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧
      ContMDiffOn IX 𝓘(ℝ, Amb →L[ℝ] S x₀) ∞ ν U ∧
      ∀ x ∈ U, ∃ eS : S x ≃L[ℝ] S x₀, ∀ v : S x, ν x (v : Amb) = eS v := by
  intro S ν
  let B := fun x : X ↦ ContinuousLinearMap.id ℝ Amb - (S x).starProjection
  have hsub : ContDiff ℝ ∞
      (fun T : Amb →L[ℝ] Amb ↦ ContinuousLinearMap.id ℝ Amb - T) :=
    ContDiff.sub contDiff_const contDiff_id
  have hB : ContMDiffOn IX 𝓘(ℝ, Amb →L[ℝ] Amb) ∞ B O :=
    hsub.contMDiff.comp_contMDiffOn
      ((smooth_immersion_normal_projection (I := I) f hf hinj).comp_contMDiffOn ha)
  have hker (x : X) : (B x).ker = S x := by
    ext v
    change v - (S x).starProjection v = 0 ↔ v ∈ S x
    rw [sub_eq_zero]
    exact eq_comm.trans (S x).starProjection_eq_self_iff
  have hrank (x : X) : Module.finrank ℝ (B x).range = Module.finrank ℝ (B x₀).range := by
    have h₀ := (B x₀).toLinearMap.finrank_range_add_finrank_ker
    have hx := (B x).toLinearMap.finrank_range_add_finrank_ker
    rw [hker x₀] at h₀
    rw [hker x] at hx
    have hdim (z : X) : Module.finrank ℝ (S z) = N - Module.finrank ℝ E :=
      immersion_normal_rank (I := I) f (a z) (hinj (a z))
    rw [hdim] at h₀ hx
    omega
  obtain ⟨U, hu, hxU, hsub, _, _, he⟩ :=
    Phase1.exists_local_constantRank_kernel_chart_over_manifold (IX := IX)
      B hO hB hx₀ (fun x _ ↦ hrank x)
  refine ⟨U, hu, hxU, hsub, contMDiffOn_const, ?_⟩
  let Charts (K : X → Submodule ℝ Amb) :=
    ∀ x ∈ U, ∃ e : K x ≃L[ℝ] K x₀,
      ∀ v : K x, (K x₀).orthogonalProjectionOnto (v : Amb) = e v
  have hcharts : Charts (fun x ↦ (B x).ker) := by
    intro x hx
    obtain ⟨φ, _, hφ⟩ := he x hx
    exact ⟨φ.symm, fun v ↦ (hφ v).symm⟩
  change Charts S
  exact Eq.mp (congrArg Charts (funext hker)) hcharts

end CriticalEmbedding.Stress
