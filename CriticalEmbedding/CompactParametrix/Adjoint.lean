module

public import CriticalEmbedding.CompactParametrix.Kernel
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The compact right error alone controls the kernel of the Hilbert adjoint. -/

@[expose] public section

namespace CriticalEmbedding.CompactParametrix

open Submodule

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Compress the right error to the orthogonal complement of the actual range.
The compression fixes this subspace, even when the range itself need not be closed. -/
theorem finiteDimensional_adjoint_ker_of_compact_rightError
    (T : E →L[𝕜] F) (S : F →L[𝕜] E)
    (hR : IsCompactOperator (ContinuousLinearMap.id 𝕜 F - T.comp S)) :
    FiniteDimensional 𝕜 (ContinuousLinearMap.adjoint T).ker := by
  rw [← T.orthogonal_range]
  let D := T.rangeᗮ
  let P := D.orthogonalProjectionOnto
  let A := ContinuousLinearMap.id 𝕜 F - T.comp S
  have hcompact : IsCompactOperator (⇑P ∘ (⇑A ∘ ⇑D.subtypeL)) :=
    (hR.comp_clm D.subtypeL).clm_comp P
  have hfix : ⇑P ∘ (⇑A ∘ ⇑D.subtypeL) = (id : D → D) := by
    funext y
    change P ((y : F) - T (S y)) = y
    have hrange : T (S y) ∈ T.range := ⟨S y, rfl⟩
    have hzero : P (T (S y)) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (T.range.le_orthogonal_orthogonal hrange)
    rw [map_sub, hzero, sub_zero]
    exact D.orthogonalProjectionOnto_mem_subspace_eq_self y
  rw [hfix] at hcompact
  exact FiniteDimensional.of_isCompactOperator_id hcompact

end CriticalEmbedding.CompactParametrix
