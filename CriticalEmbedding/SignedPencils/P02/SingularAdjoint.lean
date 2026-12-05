import CriticalEmbedding.SignedPencils.P02.SingularValueContinuity

namespace CriticalEmbedding.SignedPencils.P02

open Module

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- For square pencils the left and right Gram operators have identical
ordered eigenvalue lists, including all zeros with multiplicity. -/
theorem singularValues_adjoint_of_finrank_eq (T : E →ₗ[ℝ] F)
    (hdim : finrank ℝ E = finrank ℝ F) : T.adjoint.singularValues = T.singularValues := by
  let n := finrank ℝ E
  let bE := Module.finBasis ℝ E
  let bF := Module.finBasisOfFinrankEq ℝ F hdim.symm
  have he := (T.adjoint.isSymmetric_adjoint_comp_self.eigenvalues_eq_eigenvalues_iff
    (n := n) hdim.symm T.isSymmetric_adjoint_comp_self rfl).mpr (by
      rw [LinearMap.adjoint_adjoint, ← LinearMap.charpoly_toMatrix _ bF,
        ← LinearMap.charpoly_toMatrix _ bE, LinearMap.toMatrix_comp bF bE bF,
        LinearMap.toMatrix_comp bE bF bE, Matrix.charpoly_mul_comm])
  ext i
  by_cases hi : i < n
  · rw [T.adjoint.singularValues_of_lt hdim.symm hi, T.singularValues_of_lt rfl hi,
      he]
  · have hE : finrank ℝ E ≤ i := le_of_not_gt hi
    rw [T.singularValues_of_finrank_le hE, T.adjoint.singularValues_of_finrank_le (hdim ▸ hE)]

#print axioms singularValues_adjoint_of_finrank_eq

end CriticalEmbedding.SignedPencils.P02
