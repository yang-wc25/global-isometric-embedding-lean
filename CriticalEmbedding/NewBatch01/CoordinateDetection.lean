module

public import CriticalEmbedding.NewBatch01.QuadraticDetection

/-!
# Transport of the quadratic detector by an invertible linear change

The first homogeneous term after a coordinate change is tested after composition
with the actual derivative. This file does not identify a nonlinear pullback with
a quadratic polynomial.
-/

public section

namespace CriticalEmbedding.NewBatch01

variable {ι E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- Pairwise tests transported through one linear equivalence still detect every
quadratic form on the target. -/
theorem quadratic_eq_zero_of_equiv_basis_tests (b : Module.Basis ι ℝ E)
    (A : E ≃ₗ[ℝ] F) (Q : QuadraticForm ℝ F)
    (haxis : ∀ i, Q (A (b i)) = 0)
    (hpair : ∀ i j, Q (A (b i + b j)) = 0) : Q = 0 := by
  have h : Q.comp A.toLinearMap = 0 :=
    quadratic_eq_zero_of_basis_tests b (Q.comp A.toLinearMap) haxis hpair
  ext x
  obtain ⟨v, rfl⟩ := A.surjective x
  exact congrArg (fun q : QuadraticForm ℝ E => q v) h

end CriticalEmbedding.NewBatch01
