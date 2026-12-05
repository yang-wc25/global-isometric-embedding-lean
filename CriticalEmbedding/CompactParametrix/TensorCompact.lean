module

public import CriticalEmbedding.CompactParametrix.TensorEuclidean
public import CriticalEmbedding.NewBatch04.MatrixBlocks

/-! Compact operators tensored with a finite complex or real Euclidean factor. -/

@[expose] public noncomputable section

namespace CriticalEmbedding.CompactParametrix

open scoped TensorProduct
open CriticalEmbedding.NewBatch04

variable (𝕜 H J : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [Fintype J]
variable {H' G : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- A continuous linear map on the left tensor factor acts on each finite Hilbert coordinate. -/
theorem tensorEuclideanEquivPiLp_rTensor_apply (T : H →L[𝕜] H')
    (z : H ⊗[𝕜] EuclideanSpace 𝕜 J) (j : J) :
    tensorEuclideanEquivPiLp 𝕜 H' J ((T.rTensor (EuclideanSpace 𝕜 J)) z) j =
      T (tensorEuclideanEquivPiLp 𝕜 H J z j) := by
  induction z using TensorProduct.inductionOn with
  | tmul x v =>
    simp only [ContinuousLinearMap.rTensor_tmul, tensorEuclideanEquivPiLp_tmul_apply, map_smul]
  | add a b ha hb => simp only [map_add, PiLp.add_apply, ha, hb]

/-- Tensoring a compact endomorphism with the identity on a finite Euclidean space
preserves compactness, including when the index type is empty. -/
theorem isCompactOperator_rTensor_euclidean {T : H →L[𝕜] H} (hT : IsCompactOperator T) :
    IsCompactOperator (T.rTensor (EuclideanSpace 𝕜 J)) := by
  classical
  let e : H ⊗[𝕜] EuclideanSpace 𝕜 J ≃L[𝕜] (J → H) :=
    (tensorEuclideanEquivPiLp 𝕜 H J).toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : J => H))
  let A : Matrix J J (H →L[𝕜] H) := Matrix.diagonal fun _ => T
  have hA : IsCompactOperator (blockOperator A) := by
    apply isCompactOperator_blockOperator
    intro i j
    by_cases hij : i = j
    · subst j
      rw [show A i i = T from Matrix.diagonal_apply_eq _ _]
      exact hT
    · rw [show A i j = 0 from Matrix.diagonal_apply_ne _ hij]
      exact isCompactOperator_zero
  have he : T.rTensor (EuclideanSpace 𝕜 J) =
      e.symm.toContinuousLinearMap.comp ((blockOperator A).comp e.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro z
    apply e.injective
    change e ((T.rTensor (EuclideanSpace 𝕜 J)) z) = e (e.symm ((blockOperator A) (e z)))
    rw [e.apply_symm_apply]
    funext j
    change tensorEuclideanEquivPiLp 𝕜 H J ((T.rTensor (EuclideanSpace 𝕜 J)) z) j =
      (blockOperator A (e z)) j
    rw [tensorEuclideanEquivPiLp_rTensor_apply, blockOperator_apply]
    symm
    calc
      ∑ k, A j k (e z k) = A j j (e z j) := by
        apply Finset.sum_eq_single j
        · intro k _ hkj
          rw [show A j k = 0 from Matrix.diagonal_apply_ne' _ hkj, zero_apply]
        · simp
      _ = _ := by
        change A j j (e z j) = T (e z j)
        rw [show A j j = T from Matrix.diagonal_apply_eq _ _]
  rw [he]
  exact (hA.comp_clm e.toContinuousLinearMap).clm_comp e.symm.toContinuousLinearMap

/-- Tensoring a compact endomorphism with any bounded map from a finite Euclidean space
is compact. The target of the second map may have arbitrary dimension. -/
theorem isCompactOperator_mapL_euclidean {T : H →L[𝕜] H} (hT : IsCompactOperator T)
    (g : EuclideanSpace 𝕜 J →L[𝕜] G) :
    IsCompactOperator (TensorProduct.mapL T g) := by
  have h : IsCompactOperator ((TensorProduct.mapL (ContinuousLinearMap.id 𝕜 H) g).comp
      (T.rTensor (EuclideanSpace 𝕜 J))) := by
    rw [ContinuousLinearMap.coe_comp]
    exact (isCompactOperator_rTensor_euclidean 𝕜 H J hT).clm_comp
      (TensorProduct.mapL (ContinuousLinearMap.id 𝕜 H) g)
  simpa only [ContinuousLinearMap.mapL_comp_rTensor, ContinuousLinearMap.id_comp] using h

end CriticalEmbedding.CompactParametrix
