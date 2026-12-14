import CriticalEmbedding.SignedPencils.P04.NativeSpectralSection

/-! A positive physical phase Gram matrix forces full row rank. -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P04

open Module GlobalEmbedding.Paper CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch06
open scoped ComplexOrder MatrixOrder

/-- At a physical sample a singular row Gram operator would annihilate
both covector columns, contradicting positivity of the phase Gram matrix. -/
theorem NativePhysicalSampleAt.gram_isInvertible
    {V S N ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [Fintype ι] [DecidableEq ι]
    {j : S ≃ₗ[ℝ] SymmetricSquare V} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {e : Basis ι ℝ V} {C : S →L[ℝ] N} {D : V →L[ℝ] S →L[ℝ] N} {u : StrongDual ℝ V}
    {b : Fin 2 → StrongDual ℝ V} {Q : Fin 2 → S} {H : Matrix ι ι ℂ}
    (sample : NativePhysicalSampleAt j metric e C D u b Q H) :
    (metricRowGram metric C).IsInvertible := by
  by_contra inv
  have inverse_zero : metricRowRightInverse metric C = 0 := by
    rw [metricRowRightInverse, ContinuousLinearMap.inverse_of_not_isInvertible inv,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
  let tab (i : Fin 2) := (fullShapeJetTable j metric e (C,D) u (b i) Q).2
  have zero (i : Fin 2) : tab i = 0 := by
    funext l k
    change metricRowCoefficient metric C (mixedStressCovector j u (b i)) (D (e l) (Q k)) = 0
    simp only [metricRowCoefficient, inverse_zero, ContinuousLinearMap.comp_zero, _root_.zero_apply]
  let T := nativePhysicalPair j metric e C D u b Q
  have second : T.2 = 0 := by
    change columnsOfRealImag (Fintype.linearCombination ℝ tab (Pi.single 0 1))
      (Fintype.linearCombination ℝ tab (Pi.single 1 1)) = 0
    simp only [Fintype.linearCombination_apply_single, one_smul, zero] <;> rfl
  have gram : (phaseRowGram T.1 T.2).PosDef := sample.2.2.2.2.2.2.1
  have eq : phaseRowGram T.1 T.2 = 0 := by rw [second]; simp [phaseRowGram]
  rw [eq] at gram
  exact (lt_irrefl (0 : ℂ)) (gram.diag_pos (i := (0 : Fin 2)))

/-- The physical phase Gram supplies full row rank for the original row. -/
theorem NativePhysicalSampleAt.surjective
    {V S N ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [Fintype ι] [DecidableEq ι]
    {j : S ≃ₗ[ℝ] SymmetricSquare V} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {e : Basis ι ℝ V} {C : S →L[ℝ] N} {D : V →L[ℝ] S →L[ℝ] N} {u : StrongDual ℝ V}
    {b : Fin 2 → StrongDual ℝ V} {Q : Fin 2 → S} {H : Matrix ι ι ℂ}
    (sample : NativePhysicalSampleAt j metric e C D u b Q H) :
    Function.Surjective C :=
  fun y => ⟨metricRowRightInverse metric C y, sample.gram_isInvertible.self_apply_inverse y⟩

#print axioms NativePhysicalSampleAt.gram_isInvertible
#print axioms NativePhysicalSampleAt.surjective

end CriticalEmbedding.SignedPencils.P04
end
