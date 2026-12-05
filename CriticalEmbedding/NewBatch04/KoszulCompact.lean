module

public import CriticalEmbedding.NewBatch04.KoszulSquare
public import CriticalEmbedding.CompactParametrix.TensorCompact

/-! Compactness of the actual Hardy–Koszul square error, using the published tensor producer. -/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

open scoped TensorProduct

open CriticalEmbedding.CompactParametrix

attribute [local instance] hardyKoszulSpace_complete

set_option maxRecDepth 2048 in
/-- The same Dirac operator is an involution modulo genuine compact operators. -/
theorem isCompactOperator_hilbertKoszulDirac_square_sub_id {m : ℕ} (hm : 0 < m) :
    IsCompactOperator ((hilbertKoszulDirac m).comp (hilbertKoszulDirac m) -
      ContinuousLinearMap.id ℂ (HardyKoszulSpace m)) := by
  rw [hilbertKoszulDirac_square_sub_id hm, FunLike.coe_neg]
  apply IsCompactOperator.neg
  let g (i j : Fin m) : ExteriorHilbert m →L[ℂ] ExteriorHilbert m :=
    (exteriorHilbertOperator (exteriorContract i)).comp (exteriorHilbertOperator (exteriorCreate j))
  let E (i j : Fin m) : HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m :=
    TensorProduct.mapL (hardyCommutator j i) (g i j)
  let K : Submodule ℂ (HardyKoszulSpace m →L[ℂ] HardyKoszulSpace m) :=
    compactOperator (RingHom.id ℂ) (HardyKoszulSpace m) (HardyKoszulSpace m)
  have he (i j : Fin m) : E i j ∈ K := by
    change IsCompactOperator (TensorProduct.mapL (hardyCommutator j i) (g i j))
    have hT := isCompactOperator_hardyCommutator j i
    have h := isCompactOperator_mapL_euclidean ℂ (HardySpace m) (Finset (Fin m))
      (G := ExteriorHilbert m) (T := hardyCommutator j i) hT (g i j)
    exact h
  have hrow (i : Fin m) : (∑ j : Fin m, E i j) ∈ K :=
    K.sum_mem fun j _ => he i j
  have hsum : (∑ i : Fin m, ∑ j : Fin m, E i j) ∈ K :=
    K.sum_mem fun i _ => hrow i
  exact hsum

end CriticalEmbedding.NewBatch04
