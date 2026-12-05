module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! An actual tensor product with a finite Euclidean factor is a finite Hilbert sum.
The other factor can have arbitrary dimension. -/

@[expose] public noncomputable section

namespace CriticalEmbedding.CompactParametrix

open scoped TensorProduct

variable (𝕜 H J : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [Fintype J]

/-- Coordinates in the finite tensor factor identify its Hilbert tensor product
with a finite orthogonal sum of copies of the other factor. -/
def tensorEuclideanEquivPiLp :
    H ⊗[𝕜] EuclideanSpace 𝕜 J ≃ₗᵢ[𝕜] PiLp 2 (fun _ : J ↦ H) := by
  classical
  let coords : H ⊗[𝕜] EuclideanSpace 𝕜 J ≃ₗ[𝕜] PiLp 2 (fun _ : J ↦ H) :=
    ((WithLp.linearEquiv 2 𝕜 (J → 𝕜)).lTensor H).trans
      ((TensorProduct.piScalarRight 𝕜 𝕜 H J).trans (WithLp.linearEquiv 2 𝕜 (J → H)).symm)
  have pure_apply (x : H) (v : EuclideanSpace 𝕜 J) (j : J) :
      coords (x ⊗ₜ[𝕜] v) j = v j • x := by
    change TensorProduct.piScalarRightHom 𝕜 𝕜 H J (x ⊗ₜ[𝕜] WithLp.ofLp v) j = _
    rw [TensorProduct.piScalarRightHom_tmul]
  refine coords.isometryOfInner ?_
  intro z w
  induction z using TensorProduct.inductionOn with
  | tmul x v =>
    induction w using TensorProduct.inductionOn with
    | tmul y t =>
      simp only [PiLp.inner_apply, pure_apply, TensorProduct.inner_tmul,
        inner_smul_left, inner_smul_right, RCLike.inner_apply', Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ac_rfl
    | add a b ha hb => simp only [map_add, inner_add_right, ha, hb]
  | add a b ha hb => simp only [map_add, inner_add_left, ha, hb]

/-- The coordinate indexed by `j` of a pure tensor is the corresponding scalar multiple. -/
@[simp] theorem tensorEuclideanEquivPiLp_tmul_apply
    (x : H) (v : EuclideanSpace 𝕜 J) (j : J) :
    tensorEuclideanEquivPiLp 𝕜 H J (x ⊗ₜ[𝕜] v) j = v j • x := by
  change TensorProduct.piScalarRightHom 𝕜 𝕜 H J (x ⊗ₜ[𝕜] WithLp.ofLp v) j = _
  rw [TensorProduct.piScalarRightHom_tmul]

/-- A vector supported on one coordinate corresponds to a tensor with that unit vector. -/
@[simp] theorem tensorEuclideanEquivPiLp_symm_single [DecidableEq J] (j : J) (x : H) :
    (tensorEuclideanEquivPiLp 𝕜 H J).symm (PiLp.single 2 j x) =
      x ⊗ₜ[𝕜] EuclideanSpace.single j 1 := by
  apply (tensorEuclideanEquivPiLp 𝕜 H J).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext k : 1
  rw [tensorEuclideanEquivPiLp_tmul_apply, PiLp.single_apply, PiLp.single_apply]
  split <;> simp

/-- Completeness of the other factor makes the actual inner-product tensor product complete. -/
theorem completeSpace_tensorEuclidean [CompleteSpace H] :
    CompleteSpace (H ⊗[𝕜] EuclideanSpace 𝕜 J) :=
  (tensorEuclideanEquivPiLp 𝕜 H J).toIsometryEquiv.completeSpace

end CriticalEmbedding.CompactParametrix
