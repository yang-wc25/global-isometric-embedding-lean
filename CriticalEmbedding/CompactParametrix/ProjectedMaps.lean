module

public import Mathlib.LinearAlgebra.Projection

/-! Restrict an intertwiner to the ranges of two endomorphisms, and identify
its kernel when the source endomorphism is idempotent. -/

@[expose] public section

namespace CriticalEmbedding.CompactParametrix

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F] (T : E →ₗ[K] F)
  (p : Module.End K E) (q : Module.End K F) (hcomm : q.comp T = T.comp p)

/-- Restriction of the original map to the two ranges. -/
def rangeRestriction : p.range →ₗ[K] q.range :=
  T.restrict fun _ ⟨x, hx⟩ ↦ ⟨T x, (DFunLike.congr_fun hcomm x).trans (congrArg T hx)⟩

@[simp] theorem rangeRestriction_apply (x : p.range) :
    (rangeRestriction T p q hcomm x : F) = T x := rfl

/-- The source endomorphism preserves the actual kernel. -/
def kernelProjection : Module.End K T.ker :=
  p.restrict fun x hx ↦ by
    change T (p x) = 0
    change T x = 0 at hx
    rw [← show q (T x) = T (p x) from DFunLike.congr_fun hcomm x, hx, map_zero]

@[simp] theorem kernelProjection_apply (x : T.ker) :
    (kernelProjection T p q hcomm x : E) = p x := rfl

/-- The target endomorphism descends to the actual cokernel. -/
def quotientProjection : Module.End K (F ⧸ T.range) :=
  T.range.mapQ T.range q fun _ ⟨x, hx⟩ ↦
    ⟨p x, (DFunLike.congr_fun hcomm x).symm.trans (congrArg q hx)⟩

@[simp] theorem quotientProjection_mk (y : F) :
    quotientProjection T p q hcomm (Submodule.Quotient.mk y) = Submodule.Quotient.mk (q y) := rfl

/-- A vector in the restricted kernel is the same underlying vector in the
range of the source projection on the full kernel. -/
def projectedKernelEquiv (hp : IsIdempotentElem p) :
    (rangeRestriction T p q hcomm).ker ≃ₗ[K] (kernelProjection T p q hcomm).range where
  toFun x := by
    have hx : T (x.1 : E) = 0 := congrArg Subtype.val x.property
    let k : T.ker := ⟨x.1, hx⟩
    exact ⟨k, ⟨k, Subtype.ext ((LinearMap.IsIdempotentElem.mem_range_iff hp).mp x.1.property)⟩⟩
  invFun y := by
    have hy : (y.1 : E) ∈ p.range := by
      obtain ⟨k, hk⟩ := y.property
      exact ⟨k, congrArg Subtype.val hk⟩
    exact ⟨⟨y.1, hy⟩, Subtype.ext y.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem projectedKernelEquiv_apply (hp : IsIdempotentElem p)
    (x : (rangeRestriction T p q hcomm).ker) :
    (((projectedKernelEquiv T p q hcomm hp x).1 : T.ker) : E) = (x.1 : E) := rfl

@[simp] theorem projectedKernelEquiv_symm_apply (hp : IsIdempotentElem p)
    (y : (kernelProjection T p q hcomm).range) :
    (((projectedKernelEquiv T p q hcomm hp).symm y).1 : E) = (y.1 : E) := rfl

end CriticalEmbedding.CompactParametrix
