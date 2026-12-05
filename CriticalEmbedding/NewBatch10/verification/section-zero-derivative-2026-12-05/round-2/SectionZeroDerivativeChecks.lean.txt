import CriticalEmbedding.NewBatch10.SectionZeroDerivative

set_option pp.deepTerms true

/-! # Bijectivity of the coordinate derivative at a zero -/

open Bundle Manifold

#check @CriticalEmbedding.NewBatch10.sectionVerticalDerivativeAtZero_eq
#print axioms CriticalEmbedding.NewBatch10.sectionVerticalDerivativeAtZero_eq

example {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
    {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {E : B → Type*}
    [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle 𝕜 F E] [ContMDiffVectorBundle 1 F E I]
    (e e' : Trivialization F (TotalSpace.proj : TotalSpace F E → B))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    (s : (b : B) → E b) {x : B}
    (he : x ∈ e.baseSet) (he' : x ∈ e'.baseSet)
    (h0 : s x = 0)
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun b ↦ TotalSpace.mk' F b (s b)) x) :
    Function.Bijective (mvfderiv I (fun b ↦ (e (TotalSpace.mk' F b (s b))).2) x) ↔
      Function.Bijective (mvfderiv I (fun b ↦ (e' (TotalSpace.mk' F b (s b))).2) x) := by
  let D (t : Trivialization F (TotalSpace.proj : TotalSpace F E → B)) :
      TangentSpace I x →L[𝕜] F :=
    mvfderiv I (fun b ↦ (t (TotalSpace.mk' F b (s b))).2) x
  have inverseBijective (t : Trivialization F (TotalSpace.proj : TotalSpace F E → B))
      [MemTrivializationAtlas t] (ht : x ∈ t.baseSet) : Function.Bijective (t.symmL 𝕜 x) := by
    rw [← t.symm_continuousLinearEquivAt_eq (R := 𝕜) ht]
    exact (t.continuousLinearEquivAt 𝕜 x ht).symm.bijective
  have same : (e.symmL 𝕜 x).comp (D e) = (e'.symmL 𝕜 x).comp (D e') :=
    CriticalEmbedding.NewBatch10.sectionVerticalDerivativeAtZero_eq (I := I) e e' s he he' h0 hs
  calc
    Function.Bijective (D e) ↔ Function.Bijective ((e.symmL 𝕜 x).comp (D e)) :=
      (Function.Bijective.of_comp_iff' (inverseBijective e he) (D e)).symm
    _ ↔ Function.Bijective ((e'.symmL 𝕜 x).comp (D e')) := by rw [same]
    _ ↔ Function.Bijective (D e') :=
      Function.Bijective.of_comp_iff' (inverseBijective e' he') (D e')
