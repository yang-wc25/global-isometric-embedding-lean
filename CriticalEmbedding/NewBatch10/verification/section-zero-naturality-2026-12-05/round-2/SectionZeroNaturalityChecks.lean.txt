import CriticalEmbedding.NewBatch10.SectionZeroNaturality

set_option pp.deepTerms true

/-! # Injectivity of the ambient derivative at a zero of a section -/

open Bundle Manifold

#check @CriticalEmbedding.NewBatch10.mvfderiv_bundleMap_apply_at_section_zero
#print axioms CriticalEmbedding.NewBatch10.mvfderiv_bundleMap_apply_at_section_zero

example {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
    {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {E : B → Type*}
    [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle 𝕜 F E] [ContMDiffVectorBundle 1 F E I]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F E → B))
    [MemTrivializationAtlas e]
    (J : (b : B) → E b →L[𝕜] Z) (s : (b : B) → E b) {x : B}
    (he : x ∈ e.baseSet) (h0 : s x = 0)
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun b ↦ TotalSpace.mk' F b (s b)) x)
    (hJ : MDifferentiableAt (I.prod 𝓘(𝕜, F)) 𝓘(𝕜, Z)
      (fun z : TotalSpace F E ↦ J z.proj z.2) (TotalSpace.mk' F x (0 : E x)))
    (hinj : Function.Injective (J x)) :
    Function.Injective (mvfderiv I (fun b ↦ J b (s b)) x) ↔
      Function.Injective (mvfderiv I (fun b ↦ (e (TotalSpace.mk' F b (s b))).2) x) := by
  have hinverse : Function.Injective (e.symmL 𝕜 x) := by
    rw [← e.symm_continuousLinearEquivAt_eq (R := 𝕜) he]
    exact (e.continuousLinearEquivAt 𝕜 x he).symm.injective
  rw [CriticalEmbedding.NewBatch10.mvfderiv_bundleMap_apply_at_section_zero
    (I := I) e J s he h0 hs hJ]
  exact Function.Injective.of_comp_iff (hinj.comp hinverse)
    (mvfderiv I (fun b ↦ (e (TotalSpace.mk' F b (s b))).2) x)
