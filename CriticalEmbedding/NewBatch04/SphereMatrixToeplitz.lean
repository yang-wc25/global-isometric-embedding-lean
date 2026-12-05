import CriticalEmbedding.NewBatch04.SphereContinuousSymbolCompact
import CriticalEmbedding.NewBatch04.MatrixBlocks
import Mathlib.Topology.Instances.Matrix

/-! Toeplitz operators of continuous rectangular matrix symbols on finite Hardy sums. -/

noncomputable section

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ} {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

private def sphereMatrixEntry (F : C(ComplexUnitSphere m, Matrix I J ℂ)) (i : I) (j : J) :
    C(ComplexUnitSphere m, ℂ) := ⟨fun z => F z i j, F.continuous.matrix_elem i j⟩

/-- Apply the scalar sphere Toeplitz compression to each genuine matrix entry. -/
def sphereMatrixToeplitz (hm : 0 < m) (F : C(ComplexUnitSphere m, Matrix I J ℂ)) :
    (J → SphereHardySpace hm) →L[ℂ] (I → SphereHardySpace hm) :=
  blockOperator (fun i j => sphereToeplitz hm (sphereMatrixEntry F i j))

omit [Fintype I] in
theorem sphereMatrixToeplitz_apply (hm : 0 < m) (F : C(ComplexUnitSphere m, Matrix I J ℂ))
    (v : J → SphereHardySpace hm) (i : I) :
    sphereMatrixToeplitz hm F v i =
      ∑ j : J, sphereToeplitz hm
        (⟨fun z => F z i j, F.continuous.matrix_elem i j⟩ : C(ComplexUnitSphere m, ℂ)) (v j) :=
  blockOperator_apply _ v i

/-- The product of two matrix compressions has compact difference from compression
of the rectangular symbol product in the same order. -/
theorem sphereMatrixToeplitz_comp_sub_compact (hm : 0 < m)
    (F : C(ComplexUnitSphere m, Matrix I J ℂ))
    (G : C(ComplexUnitSphere m, Matrix J K ℂ)) :
    IsCompactOperator
      ((sphereMatrixToeplitz hm F).comp (sphereMatrixToeplitz hm G) -
        sphereMatrixToeplitz hm
          (⟨fun z => F z * G z, F.continuous.matrix_mul G.continuous⟩ :
            C(ComplexUnitSphere m, Matrix I K ℂ))) := by
  let P : C(ComplexUnitSphere m, Matrix I K ℂ) :=
    ⟨fun z => F z * G z, F.continuous.matrix_mul G.continuous⟩
  let T := sphereToeplitz hm
  apply blockOperator_comp_sub_compact
  intro i k
  have hp : sphereMatrixEntry P i k =
      ∑ j : J, sphereMatrixEntry F i j * sphereMatrixEntry G j k := by
    apply ContinuousMap.ext
    intro z
    rw [ContinuousMap.sum_apply]
    exact Matrix.mul_apply (M := F z) (N := G z) (i := i) (k := k)
  change compactCongruent
    (∑ j : J, T (sphereMatrixEntry F i j) * T (sphereMatrixEntry G j k))
    (T (sphereMatrixEntry P i k))
  rw [hp, map_sum]
  exact compactCongruent_sum Finset.univ
    (fun j => T (sphereMatrixEntry F i j) * T (sphereMatrixEntry G j k))
    (fun j => T (sphereMatrixEntry F i j * sphereMatrixEntry G j k))
    (fun j _ => sphereToeplitz_continuous_defect_compact hm
      (sphereMatrixEntry F i j) (sphereMatrixEntry G j k))

end CriticalEmbedding.NewBatch04
