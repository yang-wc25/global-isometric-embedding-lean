module

import CriticalEmbedding.CompactParametrix.TensorEuclidean

/-! Consumers of the finite Hilbert-factor tensor isometry, including actual adjoints. -/

namespace CriticalEmbedding.CompactParametrix

open scoped TensorProduct

variable {𝕜 H J : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype J]

-- With an empty right-hand coordinate set every element of the actual tensor is zero.
example (u : H ⊗[𝕜] EuclideanSpace 𝕜 (Fin 0)) : u = 0 := by
  apply (tensorEuclideanEquivPiLp 𝕜 H (Fin 0)).injective
  rw [map_zero]
  apply (WithLp.linearEquiv 2 𝕜 (Fin 0 → H)).injective
  funext j
  exact Fin.elim0 j

-- A scaled Euclidean coordinate vector recovers that scalar times the original H vector.
example [DecidableEq J] (i : J) (a : 𝕜) (x : H) :
    tensorEuclideanEquivPiLp 𝕜 H J (x ⊗ₜ[𝕜] EuclideanSpace.single i a) i = a • x := by
  rw [tensorEuclideanEquivPiLp_tmul_apply, PiLp.single_eq_same]

-- The inverse acts on an actual sum of coordinates, also when the indices coincide.
example [DecidableEq J] (i j : J) (x y : H) :
    (tensorEuclideanEquivPiLp 𝕜 H J).symm (PiLp.single 2 i x + PiLp.single 2 j y) =
      x ⊗ₜ[𝕜] EuclideanSpace.single i 1 + y ⊗ₜ[𝕜] EuclideanSpace.single j 1 := by
  simp only [map_add, tensorEuclideanEquivPiLp_symm_single]

-- The main factor may be an arbitrary complete inner-product space.
example [CompleteSpace H] : CompleteSpace (H ⊗[𝕜] EuclideanSpace 𝕜 J) :=
  completeSpace_tensorEuclidean 𝕜 H J

-- The source and target have separate Hilbert spaces and separate finite coordinate sets.
example {H' J' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [Fintype J']
    [CompleteSpace H] [CompleteSpace H'] (f : H →L[𝕜] H')
    (g : EuclideanSpace 𝕜 J →L[𝕜] EuclideanSpace 𝕜 J') :
    letI := completeSpace_tensorEuclidean 𝕜 H J
    letI := completeSpace_tensorEuclidean 𝕜 H' J'
    (TensorProduct.mapL f g).adjoint = TensorProduct.mapL f.adjoint g.adjoint := by
  let := completeSpace_tensorEuclidean 𝕜 H J
  let := completeSpace_tensorEuclidean 𝕜 H' J'
  exact TensorProduct.adjoint_mapL f g

#print axioms tensorEuclideanEquivPiLp
#print axioms tensorEuclideanEquivPiLp_tmul_apply
#print axioms tensorEuclideanEquivPiLp_symm_single
#print axioms completeSpace_tensorEuclidean

end CriticalEmbedding.CompactParametrix
