import CriticalEmbedding.SignedPencils.P02.HardyKoszulEdgeMatrix
import CriticalEmbedding.SignedPencils.P02.HilbertAmplification

/-! # The compact Hardy–Koszul square on finite matrix symbols

The source and target exterior faces may be indexed independently. Applying
the given matrix symbol before and after the corresponding Koszul matrix
has compact difference. The Koszul map on vector-valued functions is
intertwined with ordinary finite copies of the scalar face map by the
explicit transposition of the two finite coordinate indices.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

universe u v w

section Rectangular

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {I : Type u} {J : Type v} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def rectangularHilbertMap (A : J → I → (H →L[ℂ] H)) : HilbertCopies H I →L[ℂ] HilbertCopies H J :=
  ∑ j, ∑ i, (hilbertCopyInsert j).comp ((A j i).comp (PiLp.proj 2 (fun _ : I => H) i))

@[simp] theorem rectangularHilbertMap_apply (A : J → I → (H →L[ℂ] H)) (x : HilbertCopies H I) (j : J) :
    rectangularHilbertMap A x j = ∑ i, A j i (x i) := by
  simp [rectangularHilbertMap,Pi.single_apply,eq_comm]

theorem rectangularHilbertMap_compact (A : J → I → (H →L[ℂ] H))
    (h : ∀ j i, IsCompactOperator (A j i)) : IsCompactOperator (rectangularHilbertMap A) := by
  change rectangularHilbertMap A ∈ compactOperator (RingHom.id ℂ) _ _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.sum_mem
  intro i _
  exact ((h j i).comp_clm _).clm_comp _

def finiteCopiesTranspose : HilbertCopies (HilbertCopies H J) I →L[ℂ] HilbertCopies (HilbertCopies H I) J :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : J => HilbertCopies H I)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : J => copiesOperator (PiLp.proj 2 (fun _ : J => H) j))

@[simp] theorem finiteCopiesTranspose_apply (x : HilbertCopies (HilbertCopies H J) I) (j : J) (i : I) :
    finiteCopiesTranspose x j i = x i j := rfl

def finiteCopiesTransposeEquiv : HilbertCopies (HilbertCopies H J) I ≃L[ℂ] HilbertCopies (HilbertCopies H I) J where
  toFun := finiteCopiesTranspose
  invFun := finiteCopiesTranspose
  left_inv x := by apply (WithLp.ext_iff 2).mpr; rfl
  right_inv x := by apply (WithLp.ext_iff 2).mpr; rfl
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun := finiteCopiesTranspose.continuous
  continuous_invFun := finiteCopiesTranspose.continuous

end Rectangular

section Square

variable {m : ℕ} {I : Type u} {J : Type v} {V : Type w}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]

def hardyKoszulFaceMap (hm : 0 < m) (t : J → KoszulFaces (Fin m)) (s : I → KoszulFaces (Fin m)) :
    HardyVectorSpace m I →L[ℂ] HardyVectorSpace m J :=
  rectangularHilbertMap (fun j i => hardyPhysicalKoszulEntry hm (t j) (s i))

def hardyKoszulVectorFaceMap (hm : 0 < m) (t : J → KoszulFaces (Fin m)) (s : I → KoszulFaces (Fin m)) :
    HilbertCopies (HardyVectorSpace m V) I →L[ℂ] HilbertCopies (HardyVectorSpace m V) J :=
  rectangularHilbertMap (fun j i => copiesOperator (hardyPhysicalKoszulEntry hm (t j) (s i)))

theorem hardyKoszulVectorFaceMap_transpose (hm : 0 < m) (t : J → KoszulFaces (Fin m))
    (s : I → KoszulFaces (Fin m)) (x : HilbertCopies (HardyVectorSpace m V) I) :
    finiteCopiesTranspose (hardyKoszulVectorFaceMap hm t s x) =
      copiesOperator (hardyKoszulFaceMap hm t s) (finiteCopiesTranspose x) := by
  apply (WithLp.ext_iff 2).mpr
  funext v
  apply (WithLp.ext_iff 2).mpr
  funext j
  change (PiLp.proj 2 _ v) (rectangularHilbertMap _ x j) = rectangularHilbertMap _ (finiteCopiesTranspose x v) j
  simp only [rectangularHilbertMap_apply,map_sum] <;> rfl

private theorem toeplitz_compactCommutes_copiedEntry (hm : 0 < m)
    (t s : KoszulFaces (Fin m)) (A : Matrix V V C(HardySphere m,ℂ)) :
    CompactCommutes (sphereMatrixToeplitz A) (copiesOperator (hardyPhysicalKoszulEntry hm t s)) := by
  let E := hardyPhysicalKoszulEntry hm t s
  let T := sphereToeplitz m
  let C : Matrix V V (sphereHardySpace m →L[ℂ] sphereHardySpace m) :=
    fun v w => T (A v w) * E - E * T (A v w)
  have hc := matrixAmplification_compact C (fun v w => hardyPhysicalKoszulEntry_compactCommutes hm t s (A v w))
  have he : sphereMatrixToeplitz A * copiesOperator E - copiesOperator E * sphereMatrixToeplitz A =
      matrixAmplification C := by
    ext x : 1
    apply (WithLp.ext_iff 2).mpr
    funext v
    change matrixAmplification _ (copiesOperator E x) v - E (matrixAmplification _ x v) =
      matrixAmplification C x v
    simp only [matrixAmplification_apply,copiesOperator_apply,map_sum,C,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.mul_apply,Finset.sum_sub_distrib] <;> rfl
  change IsCompactOperator (sphereMatrixToeplitz A * copiesOperator E - copiesOperator E * sphereMatrixToeplitz A)
  rw [he]
  exact hc

/-- The compact difference of the two actual compositions, for an arbitrary
continuous matrix symbol, with independent even and odd face indices. -/
theorem hardyKoszulMatrix_compactSquare (hm : 0 < m) (t : J → KoszulFaces (Fin m))
    (s : I → KoszulFaces (Fin m)) (A : Matrix V V C(HardySphere m,ℂ)) :
    IsCompactOperator
      ((copiesOperator (ι := J) (sphereMatrixToeplitz A)).comp (hardyKoszulVectorFaceMap hm t s) -
       (hardyKoszulVectorFaceMap hm t s).comp (copiesOperator (ι := I) (sphereMatrixToeplitz A))) := by
  let T := sphereMatrixToeplitz A
  let E (j : J) (i : I) := copiesOperator (ι := V) (hardyPhysicalKoszulEntry hm (t j) (s i))
  let C (j : J) (i : I) := T * E j i - E j i * T
  have hc := rectangularHilbertMap_compact C
    (fun j i => toeplitz_compactCommutes_copiedEntry hm (t j) (s i) A)
  have he : (copiesOperator (ι := J) T).comp (hardyKoszulVectorFaceMap hm t s) -
      (hardyKoszulVectorFaceMap hm t s).comp (copiesOperator (ι := I) T) = rectangularHilbertMap C := by
    ext x : 1
    apply (WithLp.ext_iff 2).mpr
    funext j
    change T (rectangularHilbertMap E x j) - rectangularHilbertMap E (copiesOperator T x) j =
      rectangularHilbertMap C x j
    simp only [rectangularHilbertMap_apply,map_sum,C,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.mul_apply,Finset.sum_sub_distrib,copiesOperator_apply]
  exact he.symm ▸ hc

end Square

end CriticalEmbedding.SignedPencils.P02
