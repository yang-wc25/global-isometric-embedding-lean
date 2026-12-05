import CriticalEmbedding.Foundations.Phase1.CoordinatePencil
import CriticalEmbedding.NewBatch01.Continuation.PhysicalPencil

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Set
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {D S V W : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

set_option maxSynthPendingDepth 4

private def fixedFrameRieszPencil {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (J : K →L[ℝ] S) :
    StrongDual ℝ V →L[ℝ] StrongDual ℝ V →L[ℝ] K :=
  let R := contractionKernelCovectorOperator (j.toLinearMap.comp J.toLinearMap)
  let T := (ContinuousLinearMap.precomp (StrongDual ℝ K) R).comp
    (ContinuousLinearMap.compL ℝ K V ℝ)
  let ρ := (InnerProductSpace.toDual ℝ K).symm.toContinuousLinearEquiv.toContinuousLinearMap
  ((ContinuousLinearMap.compL ℝ (StrongDual ℝ V) (StrongDual ℝ K) K) ρ).comp T

private theorem fixedFrameRieszPencil_apply {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (J : K →L[ℝ] S) (ξ : StrongDual ℝ V) :
    fixedFrameRieszPencil j J ξ =
      (InnerProductSpace.toDual ℝ K).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (coordinatePencilOperator j ξ J) := by
  apply ContinuousLinearMap.ext
  intro b
  rfl

theorem exists_smooth_central_kernel_mixedStress_family
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] W)
    (p₀ : D) {O : Set D} (hO : IsOpen O) (hp₀ : p₀ ∈ O)
    (hB : ContDiffOn ℝ ∞ B O) (honto : Function.Surjective (B p₀)) :
    ∃ (c : KernelAtlasChart B (B p₀).ker p₀)
      (L : D → StrongDual ℝ V →L[ℝ] StrongDual ℝ V →L[ℝ] (B p₀).ker),
      c.domain ⊆ O ∧ c.inclusion p₀ = (B p₀).ker.subtypeL ∧
      c.coordinates = (B p₀).ker.orthogonalProjectionOnto ∧
      ContDiffOn ℝ ∞ L c.domain ∧ L p₀ = mixedStressRieszPencil j (B p₀) ∧
      ∀ p ∈ c.domain, ∀ ξ : StrongDual ℝ V,
        L p ξ = (InnerProductSpace.toDual ℝ (B p₀).ker).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (coordinatePencilOperator j ξ (c.inclusion p)) ∧
        (L p ξ).ker = (mixedStressPencil j (B p) ξ).ker := by
  classical
  let K := (B p₀).ker
  obtain ⟨U, hU, hpU, hsub, A, hA, hφ⟩ := exists_local_kernel_chart B hO hB hp₀ honto
  choose φ hφ₁ hφ₂ using hφ
  let c : KernelAtlasChart B K p₀ := {
    domain := U
    isOpen_domain := hU
    center_mem := hpU
    inclusion := A
    smooth_inclusion := hA
    coordinates := (B p₀).ker.orthogonalProjectionOnto
    fiberEquiv := φ
    inclusion_eq := fun p hp u => (hφ₁ p hp u).symm
    coordinates_eq := fun p hp v => (hφ₂ p hp v).symm }
  have hcenter (u : K) : φ p₀ hpU u = u := by
    calc
      φ p₀ hpU u = K.orthogonalProjectionOnto ((φ p₀ hpU u : K) : S) :=
        (K.orthogonalProjectionOnto_mem_subspace_eq_self _).symm
      _ = (φ p₀ hpU).symm (φ p₀ hpU u) := (hφ₂ p₀ hpU _).symm
      _ = u := (φ p₀ hpU).symm_apply_apply u
  have hA₀ : A p₀ = K.subtypeL := by
    apply ContinuousLinearMap.ext
    intro u
    exact (hφ₁ p₀ hpU u).symm.trans (congrArg (fun v : K => (v : S)) (hcenter u))
  let ρ := (InnerProductSpace.toDual ℝ K).symm.toContinuousLinearEquiv
  let L (p : D) := fixedFrameRieszPencil j (A p)
  have hL : ContDiffOn ℝ ∞ L U := by
    apply contDiffOn_clm_apply.mpr
    intro ξ
    have hξ := (coordinatePencilOperator (F := K) j ξ).contDiff.comp_contDiffOn hA
    let post := (ContinuousLinearMap.compL ℝ (StrongDual ℝ V) (StrongDual ℝ K) K) ρ.toContinuousLinearMap
    exact (post.contDiff.comp_contDiffOn hξ).congr (fun p _ => fixedFrameRieszPencil_apply j (A p) ξ)
  have hL₀ : L p₀ = mixedStressRieszPencil j (B p₀) := by
    change fixedFrameRieszPencil j (A p₀) = _
    rw [hA₀]
    rfl
  refine ⟨c, L, hsub, hA₀, rfl, hL, hL₀, ?_⟩
  intro p hp ξ
  have he := fixedFrameRieszPencil_apply j (A p) ξ
  refine ⟨he, ?_⟩
  calc
    (L p ξ).ker = (coordinatePencilOperator j ξ (c.inclusion p)).ker := by
      rw [show L p ξ = _ from he]
      ext b
      change ρ (coordinatePencilOperator j ξ (c.inclusion p) b) = 0 ↔ _ = 0
      exact map_eq_zero_iff ρ ρ.injective
    _ = (mixedStressPencil j (B p) ξ).ker := c.coordinatePencil_ker j ξ p hp

end CriticalEmbedding.NewBatch01
