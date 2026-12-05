import CriticalEmbedding.CompactParametrix.ProjectedCokernel

/-! Independent consumers for the kernel and quotient comparisons on projected ranges. -/

namespace CriticalEmbedding.CompactParametrix

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]
  (T : E →ₗ[K] F) (p : Module.End K E) (q : Module.End K F)
  (hcomm : q.comp T = T.comp p)

example (hp : IsIdempotentElem p) : IsIdempotentElem (kernelProjection T p q hcomm) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun hp (x : E)

example (hq : IsIdempotentElem q) : IsIdempotentElem (quotientProjection T p q hcomm) := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on T.range x fun y ↦ ?_
  exact congrArg (fun z : F ↦ T.range.mkQ z) (DFunLike.congr_fun hq y)

-- Both sides of the kernel equivalence contain the very same vector of E.
example (hp : IsIdempotentElem p) (x : (rangeRestriction T p q hcomm).ker) :
    (((projectedKernelEquiv T p q hcomm hp x).1 : T.ker) : E) = (x.1 : E) :=
  projectedKernelEquiv_apply T p q hcomm hp x

example (hp : IsIdempotentElem p) (y : (kernelProjection T p q hcomm).range) :
    (((projectedKernelEquiv T p q hcomm hp).symm y).1 : E) = (y.1 : E) :=
  projectedKernelEquiv_symm_apply T p q hcomm hp y

-- On an arbitrary target representative, the forward map is the ambient quotient map.
example (hq : IsIdempotentElem q) (y : q.range) :
    (projectedCokernelEquiv T p q hcomm hq (Submodule.Quotient.mk y) : F ⧸ T.range) =
      T.range.mkQ (y : F) :=
  projectedCokernelEquiv_apply_mk T p q hcomm hq y

-- Conversely, first project any z in F and then take its class in the restricted cokernel.
example (hq : IsIdempotentElem q) (z : F) :
    (projectedCokernelEquiv T p q hcomm hq).symm
        ⟨quotientProjection T p q hcomm (T.range.mkQ z),
          (quotientProjection T p q hcomm).mem_range_self _⟩ =
      Submodule.Quotient.mk (⟨q z, q.mem_range_self z⟩ : q.range) := by
  apply (projectedCokernelEquiv T p q hcomm hq).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [projectedCokernelEquiv_apply_mk]
  rfl

#print axioms rangeRestriction
#print axioms rangeRestriction_apply
#print axioms kernelProjection
#print axioms kernelProjection_apply
#print axioms quotientProjection
#print axioms quotientProjection_mk
#print axioms projectedKernelEquiv
#print axioms projectedKernelEquiv_apply
#print axioms projectedKernelEquiv_symm_apply
#print axioms ker_mkQ_comp_rangeSubtype
#print axioms range_mkQ_comp_rangeSubtype
#print axioms projectedCokernelEquiv
#print axioms projectedCokernelEquiv_apply_mk

end CriticalEmbedding.CompactParametrix
