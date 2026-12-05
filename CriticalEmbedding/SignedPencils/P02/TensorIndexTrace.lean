import CriticalEmbedding.SignedPencils.P02.TensorIndexAlgebra

/-! # Character of the index after tensoring with a finite representation

The kernel and cokernel actions below are the actions induced by the specified
intertwiner. Tensoring them commutes with the canonical kernel and cokernel
isomorphisms, hence multiplies the virtual trace by the trace on the new factor.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open TensorProduct
open scoped TensorProduct

variable {K E F Q : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [AddCommGroup Q] [Module K Q]

def linearKernelAction (f : E →ₗ[K] F) (a : Module.End K E) (b : Module.End K F)
    (h : ∀ x, f (a x) = b (f x)) : Module.End K f.ker :=
  a.restrict fun x hx => by
    change f (a x) = 0
    rw [h, show f x = 0 from hx, map_zero]

def linearCokernelAction (f : E →ₗ[K] F) (a : Module.End K E) (b : Module.End K F)
    (h : ∀ x, f (a x) = b (f x)) : Module.End K (F ⧸ f.range) :=
  f.range.mapQ f.range b (by
    rintro _ ⟨x,rfl⟩
    exact ⟨a x, h x⟩)

def linearIndexTrace (f : E →ₗ[K] F) (a : Module.End K E) (b : Module.End K F)
    (h : ∀ x, f (a x) = b (f x)) : K :=
  LinearMap.trace K f.ker (linearKernelAction f a b h) -
  LinearMap.trace K (F ⧸ f.range) (linearCokernelAction f a b h)

theorem tensor_intertwines (f : E →ₗ[K] F) {a : Module.End K E} {b : Module.End K F}
    (h : ∀ x, f (a x) = b (f x)) (c : Module.End K Q) (z : Q ⊗[K] E) :
    f.lTensor Q (TensorProduct.map c a z) = TensorProduct.map c b (f.lTensor Q z) := by
  induction z with
  | tmul q x => simp [h]
  | add x y hx hy => simp [hx, hy]

private theorem trace_of_intertwining_equiv (e : E ≃ₗ[K] F)
    (a : Module.End K E) (b : Module.End K F)
    (h : b.comp e.toLinearMap = e.toLinearMap.comp a) :
    LinearMap.trace K F b = LinearMap.trace K E a := by
  have he : b = e.conj a := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simpa [LinearEquiv.conj_apply_apply] using DFunLike.congr_fun h x
  rw [he, LinearMap.trace_conj']

theorem linearIndexTrace_lTensor (f : E →ₗ[K] F)
    [FiniteDimensional K Q] [FiniteDimensional K f.ker] [FiniteDimensional K (F ⧸ f.range)]
    (a : Module.End K E) (b : Module.End K F) (h : ∀ x, f (a x) = b (f x)) (c : Module.End K Q) :
    linearIndexTrace (f.lTensor Q) (TensorProduct.map c a) (TensorProduct.map c b)
      (tensor_intertwines f h c) = LinearMap.trace K Q c * linearIndexTrace f a b h := by
  let u := linearKernelAction f a b h
  let v := linearCokernelAction f a b h
  let U := linearKernelAction (f.lTensor Q) (TensorProduct.map c a) (TensorProduct.map c b)
    (tensor_intertwines f h c)
  let V := linearCokernelAction (f.lTensor Q) (TensorProduct.map c a) (TensorProduct.map c b)
    (tensor_intertwines f h c)
  let ek := tensorKernelEquiv Q f
  let ev := tensorCokernelEquiv Q f
  have hk : U.comp ek.toLinearMap = ek.toLinearMap.comp (TensorProduct.map c u) := by
    ext q x
    rfl
  have hv : (TensorProduct.map c v).comp ev.toLinearMap = ev.toLinearMap.comp V := by
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := (f.lTensor Q).range.mkQ_surjective y
    induction z with
    | tmul q x => rfl
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  change LinearMap.trace K _ U - LinearMap.trace K _ V =
    LinearMap.trace K _ c * (LinearMap.trace K _ u - LinearMap.trace K _ v)
  rw [trace_of_intertwining_equiv ek _ _ hk, ← trace_of_intertwining_equiv ev _ _ hv,
    LinearMap.trace_tensorProduct', LinearMap.trace_tensorProduct', mul_sub]

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.linearIndexTrace_lTensor
