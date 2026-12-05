import CriticalEmbedding.SignedPencils.Checks.WeakReadingLinear
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Joint weak readings at distinct directions

Fixed manuscript 1923 and 1941.  The selected groups can have different
covectors, while their weak readings lie in the same measured space.
This file preserves that dependent right-kernel family and the same held
map.  The pair normalization only needs each group's true Gram; the joint
statement also records what follows when all full readings are represented
in one ambient normal space.
-/

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule
open scoped InnerProductSpace

variable {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    {ι κ : Type*}

/-- Independence modulo the actual earlier span appends the new readings
to the same independent family.  This is the algebraic induction step;
the geometric election of the right pair is a separate producer. -/
theorem weakReadingFamily_extend (hC : Function.Surjective C)
    (old : ι → Module.Dual ℝ E) (hold : LinearIndependent ℝ old)
    (u : X) (b : κ → SignedPencilScratch.rightAt W C u)
    (hnew : LinearIndependent ℝ (fun i => (span ℝ (Set.range old)).mkQ
      (SignedPencilScratch.weakReading W C hC u (b i)))) :
    LinearIndependent ℝ (Sum.elim old
      (fun i => SignedPencilScratch.weakReading W C hC u (b i))) := by
  let S := span ℝ (Set.range old)
  let old' : ι → S := fun i => ⟨old i, subset_span ⟨i, rfl⟩⟩
  have hold' : LinearIndependent ℝ old' := by
    apply LinearIndependent.of_comp S.subtype
    exact hold
  exact hold'.sumElim_of_quotient
    (fun i => SignedPencilScratch.weakReading W C hC u (b i)) hnew

/-- Every covector label uses its own actual right kernel.  Pulling back
along the one held measurement proves independence of the full lifts. -/
theorem physicalNormalFamily_linearIndependent {N : Type*}
    [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    (hC : Function.Surjective C) (u : ι → X)
    (b : (i : ι) → SignedPencilScratch.rightAt W C (u i))
    (S₀ : Submodule ℝ (Module.Dual ℝ E))
    (hb : LinearIndependent ℝ (fun i => S₀.mkQ
      (SignedPencilScratch.weakReading W C hC (u i) (b i))))
    (B : W →ₗ[ℝ] N) (e : ι → N)
    (he : ∀ i q, ⟪e i, B q⟫_ℝ = (q : LinearMap.BilinForm ℝ X) (u i) (b i)) :
    LinearIndependent ℝ e := by
  have hread : LinearIndependent ℝ
      (fun i => SignedPencilScratch.weakReading W C hC (u i) (b i)) :=
    LinearIndependent.of_comp S₀.mkQ hb
  have hheld := hread.map' C.dualMap
    (LinearMap.ker_eq_bot.mpr (LinearMap.dualMap_injective_of_surjective hC))
  let f : N →ₗ[ℝ] Module.Dual ℝ W := B.dualMap.comp (innerₗ N)
  apply LinearIndependent.of_comp f
  convert hheld using 1
  ext i q
  change ⟪e i, B q⟫_ℝ = SignedPencilScratch.weakReading W C hC (u i) (b i) (C q)
  rw [he, SignedPencilScratch.weakReading_apply]

theorem physicalNormalFamily_gram_posDef {N : Type*} [Finite ι]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    (hC : Function.Surjective C) (u : ι → X)
    (b : (i : ι) → SignedPencilScratch.rightAt W C (u i))
    (S₀ : Submodule ℝ (Module.Dual ℝ E))
    (hb : LinearIndependent ℝ (fun i => S₀.mkQ
      (SignedPencilScratch.weakReading W C hC (u i) (b i))))
    (B : W →ₗ[ℝ] N) (e : ι → N)
    (he : ∀ i q, ⟪e i, B q⟫_ℝ = (q : LinearMap.BilinForm ℝ X) (u i) (b i)) :
    (Matrix.gram ℝ e).PosDef :=
  Matrix.posDef_gram_of_linearIndependent
    (physicalNormalFamily_linearIndependent W C hC u b S₀ hb B e he)

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.weakReadingFamily_extend
#print axioms CriticalEmbedding.SignedPencils.P03.physicalNormalFamily_linearIndependent
#print axioms CriticalEmbedding.SignedPencils.P03.physicalNormalFamily_gram_posDef
