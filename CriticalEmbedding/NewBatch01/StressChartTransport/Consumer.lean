import CriticalEmbedding.NewBatch01.StressChartTransport.Fixed
import CriticalEmbedding.NewBatch01.MovingPencil.Family

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Set
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

set_option maxSynthPendingDepth 4 in
example :
    ∀ {D S V Y : Type*}
      [NormedAddCommGroup D] [NormedSpace ℝ D]
      [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
      (j : D → S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] Y)
      (p₀ : D) {O : Set D} (_hO : IsOpen O) (_hp₀ : p₀ ∈ O)
      (_hB : ContDiffOn ℝ ∞ B O) (_honto : Function.Surjective (B p₀)),
    let E := fun p : D => ((j p).trans (j p₀).symm).toContinuousLinearEquiv
    let J := fun p : D => (E p).toContinuousLinearMap
    let R := fun p : D => (E p).symm.toContinuousLinearMap
    let Bfix := fun p : D => (B p).comp (R p)
    ContDiffOn ℝ ∞ J O →
      Bfix p₀ = B p₀ ∧
      ∃ (c : KernelAtlasChart Bfix (Bfix p₀).ker p₀)
        (L : D → StrongDual ℝ V →L[ℝ] StrongDual ℝ V →L[ℝ] (Bfix p₀).ker),
        c.domain ⊆ O ∧ c.inclusion p₀ = (Bfix p₀).ker.subtypeL ∧
        c.coordinates = (Bfix p₀).ker.orthogonalProjectionOnto ∧
        ContDiffOn ℝ ∞ L c.domain ∧
        L p₀ = mixedStressRieszPencil (j p₀) (Bfix p₀) ∧
        ∀ p ∈ c.domain, ∀ ξ : StrongDual ℝ V,
          L p ξ = (InnerProductSpace.toDual ℝ (Bfix p₀).ker).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (coordinatePencilOperator (j p₀) ξ (c.inclusion p)) ∧
          (L p ξ).ker = (normedMixedStressPencil (j p) (B p) ξ).ker
  := by
  intro D S V Y _ _ _ _ _ _ _ _ _ _ j B p₀ O hO hp₀ hB honto E J R Bfix hJ
  obtain ⟨hcenter, hsmooth, _, hker, _⟩ :=
    fixed_row_data_of_moving_stress_chart j B p₀ hO hp₀ hB hJ
  have hfixedOnto : Function.Surjective (Bfix p₀) := by
    rw [show Bfix p₀ = B p₀ from hcenter]
    exact honto
  obtain ⟨c, L, hdomain, hinclusion, hcoordinates, hL, hLcenter, hfiber⟩ :=
    exists_smooth_central_kernel_mixedStress_family (j p₀) Bfix p₀ hO hp₀ hsmooth hfixedOnto
  refine ⟨hcenter, c, L, hdomain, hinclusion, hcoordinates, hL, hLcenter, ?_⟩
  intro p hp ξ
  obtain ⟨hformula, hfixed⟩ := hfiber p hp ξ
  refine ⟨hformula, ?_⟩
  change (L p ξ).ker = (normedMixedStressPencil (j p₀) (Bfix p) ξ).ker at hfixed
  exact hfixed.trans (hker p ξ)

end CriticalEmbedding.NewBatch01
