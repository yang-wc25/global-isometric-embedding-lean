import Mathlib.Algebra.Module.LinearMap.Prod
import CriticalEmbedding.Stress.Phase1.FiberInterface

/-!
# The same held rows and residual compression

The residual rows are evaluated on the full stress fiber first and then
restricted to the actual held kernel.  Stacking those two actual row maps
characterizes their joint surjectivity; no choice of a replacement kernel or
of new coefficient fields is involved.  This is the algebraic bridge used
when preserving an already selected coefficient field under small coupling.
-/

noncomputable section

namespace CriticalEmbedding.Stress

section Algebra

variable {𝕜 S T E : Type*} [Field 𝕜]
  [AddCommGroup S] [Module 𝕜 S]
  [AddCommGroup T] [Module 𝕜 T]
  [AddCommGroup E] [Module 𝕜 E]

/-- Joint surjectivity is equivalent to surjectivity of the held rows and
surjectivity of the residual rows on their actual kernel. -/
theorem surjective_prod_iff_held_kernel (B : S →ₗ[𝕜] T) (C : S →ₗ[𝕜] E) :
    Function.Surjective (B.prod C) ↔
      Function.Surjective B ∧ Function.Surjective (C.domRestrict B.ker) := by
  constructor
  · intro h
    constructor
    · intro b
      obtain ⟨v, hv⟩ := h (b, 0)
      exact ⟨v, congrArg Prod.fst hv⟩
    · intro e
      obtain ⟨v, hv⟩ := h (0, e)
      exact ⟨⟨v, congrArg Prod.fst hv⟩, congrArg Prod.snd hv⟩
  · rintro ⟨hB, hC⟩ ⟨b, e⟩
    obtain ⟨v, hv⟩ := hB b
    obtain ⟨k, hk⟩ := hC (e - C v)
    refine ⟨v + (k : S), Prod.ext ?_ ?_⟩
    · change B (v + (k : S)) = b
      rw [map_add, hv, show B (k : S) = 0 from k.property, add_zero]
    · change C (v + (k : S)) = e
      change C (k : S) = e - C v at hk
      rw [map_add, hk, add_sub_cancel]

end Algebra

section ActualCompression

variable {Y Z ι : Type*} [Fintype ι] {q : ℕ} {V E : Y → Type*}
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, NormedAddCommGroup (E y)] [∀ y, NormedSpace ℝ (E y)]
  (slow : Z → Y)
  (held : (z : Z) → V (slow z) →ₗ[ℝ] (Fin q → ℝ))
  (row : (z : Z) → ι → V (slow z) →ₗ[ℝ] ℝ)
  (A : (y : Y) → ι → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E y)
  (angle : Z → ι → Real.Angle)
  (r : ι → Real.Angle → EuclideanSpace ℝ (Fin 4))

/-- The same slow coefficient field and actual masked rows, before restricting
to the held kernel at the complete mark. -/
def ambientCompression (z : Z) : V (slow z) →ₗ[ℝ] E (slow z) :=
  ∑ i : ι, (row z i).smulRight (A (slow z) i (r i (angle z i)))

theorem ambientCompression_restrict (z : Z) :
    (ambientCompression slow row A angle r z).domRestrict (held z).ker =
      Phase1.compression slow held row A angle r z := by
  ext Q
  simp only [ambientCompression, LinearMap.domRestrict_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, Phase1.compression_apply]

/-- The full stacked operator is onto exactly when the actual held operator
and its residual compression are onto, using the same coefficient field A. -/
theorem surjective_held_ambientCompression_iff (z : Z) :
    Function.Surjective ((held z).prod (ambientCompression slow row A angle r z)) ↔
      Function.Surjective (held z) ∧
        Function.Surjective (Phase1.compression slow held row A angle r z) := by
  rw [surjective_prod_iff_held_kernel, ambientCompression_restrict]

end ActualCompression

#print axioms surjective_prod_iff_held_kernel
#print axioms ambientCompression_restrict
#print axioms surjective_held_ambientCompression_iff

end CriticalEmbedding.Stress
