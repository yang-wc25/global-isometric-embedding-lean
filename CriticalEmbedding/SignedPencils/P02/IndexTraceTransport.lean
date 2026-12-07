import CriticalEmbedding.SignedPencils.P02.TensorIndexTrace
import CriticalEmbedding.SignedPencils.P02.FredholmInvolution
import Mathlib.Analysis.Complex.Basic

/-!
# Transport of the actual kernel and cokernel character

Changing both source and target by specified linear equivalences transports
the kernel and cokernel actions. This identifies the Hilbert coordinate
models with the algebraic tensor models without changing the index object.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

section LinearTransport

variable {K E F E' F' : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup E'] [Module K E'] [AddCommGroup F'] [Module K F']

def kernelEquivOfSquare (T : E →ₗ[K] F) (T' : E' →ₗ[K] F')
    (e : E ≃ₗ[K] E') (f : F ≃ₗ[K] F') (h : ∀ x, T' (e x) = f (T x)) :
    T.ker ≃ₗ[K] T'.ker where
  toFun x := ⟨e x, by
    change T' (e x) = 0
    rw [h, show T x = 0 from x.property, map_zero]⟩
  invFun y := ⟨e.symm y, by
    change T (e.symm y) = 0
    apply f.injective
    rw [← h, e.apply_symm_apply, show T' y = 0 from y.property, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  map_add' x y := Subtype.ext (map_add e (x : E) (y : E))
  map_smul' c x := Subtype.ext (map_smul e c (x : E))

theorem range_map_of_square (T : E →ₗ[K] F) (T' : E' →ₗ[K] F')
    (e : E ≃ₗ[K] E') (f : F ≃ₗ[K] F') (h : ∀ x, T' (e x) = f (T x)) :
    T.range.map f.toLinearMap = T'.range := by
  apply le_antisymm
  · rintro _ ⟨y,⟨x,rfl⟩,rfl⟩
    exact ⟨e x, h x⟩
  · rintro _ ⟨y,rfl⟩
    refine ⟨T (e.symm y), ⟨e.symm y,rfl⟩,?_⟩
    change f (T (e.symm y)) = T' y
    exact (h (e.symm y)).symm.trans (congrArg T' (e.apply_symm_apply y))

def cokernelEquivOfSquare (T : E →ₗ[K] F) (T' : E' →ₗ[K] F')
    (e : E ≃ₗ[K] E') (f : F ≃ₗ[K] F') (h : ∀ x, T' (e x) = f (T x)) :
    (F ⧸ T.range) ≃ₗ[K] (F' ⧸ T'.range) :=
  Submodule.Quotient.equiv T.range T'.range f (range_map_of_square T T' e f h)

theorem trace_eq_of_equiv_intertwining (e : E ≃ₗ[K] E')
    (a : Module.End K E) (a' : Module.End K E') (h : ∀ x, a' (e x) = e (a x)) :
    LinearMap.trace K E' a' = LinearMap.trace K E a := by
  have he : a' = e.conj a := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa only [LinearEquiv.conj_apply_apply, e.symm_apply_apply] using h x
  rw [he, LinearMap.trace_conj']

/-- Both induced actions, not just their dimensions, are preserved by
the actual coordinate changes in a commuting square. -/
theorem linearIndexTrace_transport (T : E →ₗ[K] F) (T' : E' →ₗ[K] F')
    (e : E ≃ₗ[K] E') (f : F ≃ₗ[K] F') (h : ∀ x, T' (e x) = f (T x))
    (a : Module.End K E) (b : Module.End K F)
    (a' : Module.End K E') (b' : Module.End K F')
    (ht : ∀ x, T (a x) = b (T x)) (ht' : ∀ x, T' (a' x) = b' (T' x))
    (ha : ∀ x, a' (e x) = e (a x)) (hb : ∀ y, b' (f y) = f (b y)) :
    linearIndexTrace T' a' b' ht' = linearIndexTrace T a b ht := by
  let ek := kernelEquivOfSquare T T' e f h
  let ec := cokernelEquivOfSquare T T' e f h
  have hk : ∀ x, linearKernelAction T' a' b' ht' (ek x) =
      ek (linearKernelAction T a b ht x) := by
    intro x
    apply Subtype.ext
    exact ha x
  have hc : ∀ y, linearCokernelAction T' a' b' ht' (ec y) =
      ec (linearCokernelAction T a b ht y) := by
    intro y
    obtain ⟨z,rfl⟩ := T.range.mkQ_surjective y
    change T'.range.mkQ (b' (f z)) = T'.range.mkQ (f (b z))
    exact congrArg T'.range.mkQ (hb z)
  unfold linearIndexTrace
  rw [trace_eq_of_equiv_intertwining ek _ _ hk,
    trace_eq_of_equiv_intertwining ec _ _ hc]

end LinearTransport

section BoundedTransport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem fredholmIndexTrace_eq_linearIndexTrace (T : E →L[ℂ] F)
    (a : Module.End ℂ E) (b : Module.End ℂ F) (h : ∀ x, T (a x) = b (T x)) :
    fredholmIndexTrace T a b h = linearIndexTrace T.toLinearMap a b h := rfl

end BoundedTransport

end CriticalEmbedding.SignedPencils.P02
