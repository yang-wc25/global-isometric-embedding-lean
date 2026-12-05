module

import CriticalEmbedding.CompactParametrix.SquareZeroHilbert
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A nonzero real differential on the complex plane and the zero-dimensional boundary. -/

namespace CriticalEmbedding.CompactParametrix

-- On the real plane this map takes x + iy to y. It sends i to 1 and kills the real axis.
private noncomputable def differential : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp Complex.imCLM

private theorem differential_sq : differential.comp differential = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  simp [differential]

example (z : ℂ) :
    differential Complex.I = 1 ∧
      ‖(differential + differential.adjoint) z‖ ^ 2 =
        ‖differential z‖ ^ 2 + ‖differential.adjoint z‖ ^ 2 := by
  exact ⟨by simp [differential], norm_add_adjoint_sq_of_square_zero differential differential_sq z⟩

-- A vector with nonzero differential cannot belong to this concrete harmonic kernel.
example : Complex.I ∉ (differential + differential.adjoint).ker := by
  rw [ker_add_adjoint_eq_inf_of_square_zero differential differential_sq]
  intro h
  have hz : differential Complex.I = 0 := h.1
  simp [differential] at hz

-- Every bounded complex differential on the zero Hilbert space has full harmonic kernel.
example (δ : EuclideanSpace ℂ (Fin 0) →L[ℂ] EuclideanSpace ℂ (Fin 0)) :
    (δ + δ.adjoint).ker = ⊤ := by
  have hall (x y : EuclideanSpace ℂ (Fin 0)) : x = y := by
    apply PiLp.ext
    intro i
    exact Fin.elim0 i
  have hsq : δ.comp δ = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    exact hall _ _
  rw [ker_add_adjoint_eq_inf_of_square_zero δ hsq]
  apply top_unique
  intro x _
  change δ x = 0 ∧ δ.adjoint x = 0
  exact ⟨hall _ _, hall _ _⟩

#print axioms norm_add_adjoint_sq_of_square_zero
#print axioms ker_add_adjoint_eq_inf_of_square_zero

end CriticalEmbedding.CompactParametrix
