module

import CriticalEmbedding.CompactParametrix.TensorCompact
import CriticalEmbedding.NewBatch04.Commutator

/-! Compact tensor errors, including the published concrete Hardy shift commutator. -/

namespace CriticalEmbedding.CompactParametrix

open scoped TensorProduct

variable {𝕜 H G J : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [Fintype J]

-- Naturality on an elementary tensor with potentially different source and target Hilbert spaces.
example (T : H →L[𝕜] G) (x : H) (v : EuclideanSpace 𝕜 J) (j : J) :
    tensorEuclideanEquivPiLp 𝕜 G J ((T.rTensor (EuclideanSpace 𝕜 J)) (x ⊗ₜ[𝕜] v)) j =
      v j • T x := by
  rw [tensorEuclideanEquivPiLp_rTensor_apply, tensorEuclideanEquivPiLp_tmul_apply, map_smul]

-- The finite factor can be empty.
example {T : H →L[𝕜] H} (hT : IsCompactOperator T) :
    IsCompactOperator (T.rTensor (EuclideanSpace 𝕜 (Fin 0))) :=
  isCompactOperator_rTensor_euclidean (𝕜 := 𝕜) (H := H) (J := Fin 0) hT

-- Neither the first space nor the output of the second map has a dimension or completeness bound.
example {T : H →L[𝕜] H} (hT : IsCompactOperator T) (g : EuclideanSpace 𝕜 J →L[𝕜] G) :
    IsCompactOperator (TensorProduct.mapL T g) :=
  isCompactOperator_mapL_euclidean (𝕜 := 𝕜) (H := H) (J := J) hT g

open CriticalEmbedding.NewBatch04 in
-- Spell out the actual bounded shift commutator on normalized Hardy coefficients.
example {m : ℕ} (j l : Fin m) {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (g : EuclideanSpace ℂ (Finset (Fin m)) →L[ℂ] Y) :
    IsCompactOperator (TensorProduct.mapL
      ((hardyShift j).adjoint.comp (hardyShift l) - (hardyShift l).comp (hardyShift j).adjoint) g) :=
  isCompactOperator_mapL_euclidean (𝕜 := ℂ) (H := HardySpace m) (J := Finset (Fin m))
    (isCompactOperator_hardyCommutator j l) g

#print axioms tensorEuclideanEquivPiLp_rTensor_apply
#print axioms isCompactOperator_rTensor_euclidean
#print axioms isCompactOperator_mapL_euclidean

end CriticalEmbedding.CompactParametrix
