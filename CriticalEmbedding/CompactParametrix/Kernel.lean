module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Finite kernel and cokernel of an operator invertible modulo compacts

The left error fixes the kernel pointwise. The quotient map onto the cokernel
absorbs the right error. Both facts give a compact identity on the relevant
space, the latter after using openness of the quotient map.
-/

public section

open scoped Topology

namespace CriticalEmbedding.CompactParametrix

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (T : E →L[𝕜] F) (S : F →L[𝕜] E)

/-- A compact left error acts as the identity on the closed kernel. -/
theorem finiteDimensional_ker_of_compact_leftError
    (hL : IsCompactOperator (ContinuousLinearMap.id 𝕜 E - S.comp T)) :
    FiniteDimensional 𝕜 T.ker := by
  let A := ContinuousLinearMap.id 𝕜 E - S.comp T
  have hfix (x : E) (hx : x ∈ T.ker) : A x = x := by
    change T x = 0 at hx
    change x - S (T x) = x
    simp [hx]
  have hmaps (x : E) (hx : x ∈ T.ker) : A.toLinearMap x ∈ T.ker := by
    change A x ∈ T.ker
    rwa [hfix x hx]
  have hcompact : IsCompactOperator (A.toLinearMap.restrict hmaps) :=
    IsCompactOperator.restrict (f := A.toLinearMap) hL hmaps T.isClosed_ker
  have hid : ⇑(A.toLinearMap.restrict hmaps) = (id : T.ker → T.ker) := by
    funext x
    exact Subtype.ext (hfix x x.property)
  rw [hid] at hcompact
  exact FiniteDimensional.of_isCompactOperator_id hcompact

/-- With closed range, a compact right error induces a compact identity on the cokernel. -/
theorem finiteDimensional_coker_of_compact_rightError
    (hR : IsCompactOperator (ContinuousLinearMap.id 𝕜 F - T.comp S))
    (hclosed : IsClosed (T.range : Set F)) : FiniteDimensional 𝕜 (F ⧸ T.range) := by
  let : IsClosed (T.range : Set F) := hclosed
  let π := T.range.mkQL
  have hπ (x : F) : π (T (S x)) = 0 :=
    (Submodule.Quotient.mk_eq_zero T.range).mpr ⟨S x, rfl⟩
  have hcomp :
      ⇑π ∘ ⇑(ContinuousLinearMap.id 𝕜 F - T.comp S) = ⇑π := by
    funext x
    change π (x - T (S x)) = π x
    rw [map_sub, hπ x, sub_zero]
  have hcompact := hR.clm_comp π
  rw [hcomp] at hcompact
  obtain ⟨K, hK, hpre⟩ := hcompact
  apply FiniteDimensional.of_isCompactOperator_id
  refine ⟨K, hK, ?_⟩
  change K ∈ 𝓝 (0 : F ⧸ T.range)
  have hopen := T.range.isOpenQuotientMap_mkQL.map_nhds_eq 0
  rw [map_zero] at hopen
  rw [← hopen]
  exact hpre

end CriticalEmbedding.CompactParametrix
