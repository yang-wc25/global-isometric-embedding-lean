import CriticalEmbedding.CompactParametrix.Kernel
import CriticalEmbedding.CompactParametrix.ClosedRange
import CriticalEmbedding.CompactParametrix.Adjoint

/-! Independent consumers of the five one-sided compact-error results. -/

namespace CriticalEmbedding.CompactParametrix

open Submodule

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  (T : E →L[𝕜] F) (S : F →L[𝕜] E)

example (hL : IsCompactOperator (ContinuousLinearMap.id 𝕜 E - S.comp T)) :
    FiniteDimensional 𝕜 T.ker ∧ IsClosed (T.range : Set F) ∧
      ∃ K, AntilipschitzWith K (T.domRestrict T.kerᗮ) :=
  ⟨finiteDimensional_ker_of_compact_leftError T S hL,
    isClosed_range_of_compact_leftError T S hL,
    exists_antilipschitz_kerOrthogonal_of_compact_leftError T S hL⟩

example (hR : IsCompactOperator (ContinuousLinearMap.id 𝕜 F - T.comp S)) :
    FiniteDimensional 𝕜 (ContinuousLinearMap.adjoint T).ker :=
  finiteDimensional_adjoint_ker_of_compact_rightError T S hR

example (hR : IsCompactOperator (ContinuousLinearMap.id 𝕜 F - T.comp S))
    (hclosed : IsClosed (T.range : Set F)) :
    FiniteDimensional 𝕜 (F ⧸ T.range) :=
  finiteDimensional_coker_of_compact_rightError T S hR hclosed

-- With both errors, the left-error conclusion supplies the closed range for the quotient.
example (hL : IsCompactOperator (ContinuousLinearMap.id 𝕜 E - S.comp T))
    (hR : IsCompactOperator (ContinuousLinearMap.id 𝕜 F - T.comp S)) :
    FiniteDimensional 𝕜 (F ⧸ T.range) ∧ FiniteDimensional 𝕜 (E ⧸ S.range) :=
  ⟨finiteDimensional_coker_of_compact_rightError T S hR (isClosed_range_of_compact_leftError T S hL),
    finiteDimensional_coker_of_compact_rightError S T hL (isClosed_range_of_compact_leftError S T hR)⟩

#print axioms finiteDimensional_ker_of_compact_leftError
#print axioms exists_antilipschitz_kerOrthogonal_of_compact_leftError
#print axioms isClosed_range_of_compact_leftError
#print axioms finiteDimensional_coker_of_compact_rightError
#print axioms finiteDimensional_adjoint_ker_of_compact_rightError

end CriticalEmbedding.CompactParametrix
