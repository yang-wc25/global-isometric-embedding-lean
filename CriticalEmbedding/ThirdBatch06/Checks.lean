import CriticalEmbedding.ThirdBatch06.CubicWitness
import CriticalEmbedding.ThirdBatch06.ContractionCoordinates
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix
open CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06

#check CriticalEmbedding.ThirdBatch06.weightedReadings
#check CriticalEmbedding.ThirdBatch06.weightedReadings_surjective
#check CriticalEmbedding.ThirdBatch06.weightedReadings_rank_fibers
#check CriticalEmbedding.ThirdBatch06.contractionReadings
#check CriticalEmbedding.ThirdBatch06.prescribedContractionTables
#check CriticalEmbedding.ThirdBatch06.contractionReadings_prescribed
#check CriticalEmbedding.ThirdBatch06.contractionReadings_physical

#print axioms CriticalEmbedding.ThirdBatch06.weightedReadings
#print axioms CriticalEmbedding.ThirdBatch06.weightedReadings_surjective
#print axioms CriticalEmbedding.ThirdBatch06.weightedReadings_rank_fibers
#print axioms CriticalEmbedding.ThirdBatch06.contractionReadings
#print axioms CriticalEmbedding.ThirdBatch06.prescribedContractionTables
#print axioms CriticalEmbedding.ThirdBatch06.contractionReadings_prescribed
#print axioms CriticalEmbedding.ThirdBatch06.contractionReadings_physical

-- The three nonzero weights over F₂ cover every test vector with their
-- kernels. The coordinate readings still interpolate every triple.
example :
    let p : Fin 2 → Module.Dual (ZMod 2) (Fin 2 → ZMod 2) := fun j => LinearMap.proj j
    let w : Fin 3 → Module.Dual (ZMod 2) (Fin 2 → ZMod 2) := ![p 0, p 1, p 0 + p 1]
    (¬ ∃ v, ∀ i, w i v ≠ 0) ∧
      Function.Surjective (weightedReadings (Pi.basisFun (ZMod 2) (Fin 3)).dualBasis w) := by
  dsimp only
  constructor
  · rintro ⟨v, hv⟩
    have h0 : v 0 ≠ 0 := hv 0
    have h1 : v 1 ≠ 0 := hv 1
    have h2 : v 0 + v 1 ≠ 0 := hv 2
    have add_eq : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a + b = 0 := by decide
    exact h2 (add_eq _ _ h0 h1)
  · apply weightedReadings_surjective _ _ (Pi.basisFun (ZMod 2) (Fin 3)).dualBasis.linearIndependent
    intro i hzero
    have heval (v : Fin 2 → ZMod 2) := DFunLike.congr_fun hzero v
    fin_cases i
    · exact (by decide : (1 : ZMod 2) ≠ 0) (heval ![1, 0])
    · exact (by decide : (1 : ZMod 2) ≠ 0) (heval ![0, 1])
    · have h : (1 : ZMod 2) + 0 = 0 := heval ![1, 0]
      exact (by decide : (1 : ZMod 2) + 0 ≠ 0) h

-- A zero selected weight annihilates one full output coordinate.
example : ¬ Function.Surjective (weightedReadings (ι := Fin 1) (ρ := Fin 1)
    (fun _ => (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (fun _ => 0)) := by
  intro h
  obtain ⟨x, hx⟩ := h (fun _ => 1)
  exact zero_ne_one (show (0 : ℝ) = 1 from congrFun hx 0)

-- Raw tables in position-first order give different off-diagonal entries
-- for the complex skew matrix and the Hermitian matrix.
example :
    let R : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![![!![0, -1; 1, 0], !![3, 1; -3, 5]],
        ![!![-3, 3; -1, -5], !![0, -3; 3, 0]]]
    (contractionReadings R).1 0 1 = (⟨4, 8⟩ : ℂ) ∧
      (contractionReadings R).2 0 1 = (⟨-2, 4⟩ : ℂ) ∧
      (contractionReadings R).2 1 0 = (⟨-2, -4⟩ : ℂ) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> apply Complex.ext <;>
    norm_num [contractionReadings, columnsOfRealImag, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.conjTranspose_apply, Complex.mul_re, Complex.mul_im,
      Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.ext_iff]
