import CriticalEmbedding.NewBatch10.BundleProductProjections

/-! # Kernel and analytic-order checks for the two fiberwise product projections -/

open Bundle Manifold
open scoped ContDiff

#check @CriticalEmbedding.NewBatch10.contMDiff_fiberwiseProd_fst
#print axioms CriticalEmbedding.NewBatch10.contMDiff_fiberwiseProd_fst
#check @CriticalEmbedding.NewBatch10.contMDiff_fiberwiseProd_snd
#print axioms CriticalEmbedding.NewBatch10.contMDiff_fiberwiseProd_snd

-- Both components of the Cartesian pair keep the base point of the same input.
example {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {L : B → Type*} [∀ b, Zero (L b)] [∀ b, TopologicalSpace (L b)]
    [TopologicalSpace (TotalSpace ℝ L)] [FiberBundle ℝ L] :
    ContMDiff (I.prod 𝓘(ℝ, ℝ × (Fin 0 → ℝ)))
      ((I.prod 𝓘(ℝ, ℝ)).prod (I.prod 𝓘(ℝ, Fin 0 → ℝ))) ω
      (fun z : TotalSpace (ℝ × (Fin 0 → ℝ)) (L ×ᵇ Bundle.Trivial B (Fin 0 → ℝ)) ↦
        (TotalSpace.mk' ℝ (E := L) z.proj z.2.1,
         TotalSpace.mk' (Fin 0 → ℝ) (E := Bundle.Trivial B (Fin 0 → ℝ)) z.proj z.2.2)) := by
  exact (CriticalEmbedding.NewBatch10.contMDiff_fiberwiseProd_fst
    (I := I) (F₁ := ℝ) (F₂ := Fin 0 → ℝ) (E₁ := L) (E₂ := Bundle.Trivial B (Fin 0 → ℝ))
    (k := ω)).prodMk (CriticalEmbedding.NewBatch10.contMDiff_fiberwiseProd_snd
      (I := I) (F₁ := ℝ) (F₂ := Fin 0 → ℝ) (E₁ := L) (E₂ := Bundle.Trivial B (Fin 0 → ℝ))
      (k := ω))
