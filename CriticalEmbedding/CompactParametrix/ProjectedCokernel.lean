module

public import CriticalEmbedding.CompactParametrix.ProjectedMaps
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Projection

/-! The cokernel of a map restricted to the ranges of two commuting projections
identifies with the range of the induced projection on the original cokernel. -/

@[expose] public section

namespace CriticalEmbedding.CompactParametrix

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]
  (T : E →ₗ[K] F) (p : Module.End K E) (q : Module.End K F)
  (hcomm : q.comp T = T.comp p)

/-- If an element of the target projection range is in the range of the original
map, projecting any preimage produces a preimage in the source projection range. -/
theorem ker_mkQ_comp_rangeSubtype (hq : IsIdempotentElem q) :
    (T.range.mkQ.comp q.range.subtype).ker = (rangeRestriction T p q hcomm).range := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ : (y : F) ∈ T.range := (Submodule.Quotient.mk_eq_zero T.range).mp hy
    refine ⟨⟨p x, p.mem_range_self x⟩, Subtype.ext ?_⟩
    change T (p x) = (y : F)
    calc
      T (p x) = q (T x) := (DFunLike.congr_fun hcomm x).symm
      _ = y := by rw [hx, (LinearMap.IsIdempotentElem.mem_range_iff hq).mp y.property]
  · rintro ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero T.range).mpr (T.mem_range_self (x : E))

/-- The quotient map sends the range of the target endomorphism onto the range
of its induced action on the quotient. -/
theorem range_mkQ_comp_rangeSubtype :
    (T.range.mkQ.comp q.range.subtype).range = (quotientProjection T p q hcomm).range := by
  rw [LinearMap.range_comp, Submodule.range_subtype, quotientProjection, Submodule.range_mapQ]

/-- The canonical cokernel equivalence on projected ranges. The target endomorphism
being idempotent suffices for the construction. -/
noncomputable def projectedCokernelEquiv (hq : IsIdempotentElem q) :
    (q.range ⧸ (rangeRestriction T p q hcomm).range) ≃ₗ[K]
      (quotientProjection T p q hcomm).range :=
  (Submodule.quotEquivOfEq _ _ (ker_mkQ_comp_rangeSubtype T p q hcomm hq).symm).trans
    ((T.range.mkQ.comp q.range.subtype).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (range_mkQ_comp_rangeSubtype T p q hcomm)))

/-- On a representative, the equivalence takes its class in the original cokernel. -/
@[simp] theorem projectedCokernelEquiv_apply_mk (hq : IsIdempotentElem q) (y : q.range) :
    (projectedCokernelEquiv T p q hcomm hq (Submodule.Quotient.mk y) : F ⧸ T.range) =
      T.range.mkQ (y : F) :=
  rfl

end CriticalEmbedding.CompactParametrix
