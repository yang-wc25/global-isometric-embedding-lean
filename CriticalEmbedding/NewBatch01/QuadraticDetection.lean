module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Detection of quadratic forms in basis coordinates

In the determinantal-cone argument of TeX lines 1959–1965, evaluating on coordinate
axes and sums of pairs recovers every entry of the polar form. The basis can be empty.
-/

public section

namespace CriticalEmbedding.NewBatch01

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The diagonal and the sums of pairs of basis vectors determine a quadratic form. -/
theorem quadratic_eq_zero_of_basis_tests (b : Module.Basis ι ℝ V) (Q : QuadraticForm ℝ V)
    (haxis : ∀ i, Q (b i) = 0) (hpair : ∀ i j, Q (b i + b j) = 0) : Q = 0 := by
  apply QuadraticMap.polarBilin_injective (isUnit_iff_ne_zero.mpr two_ne_zero)
  apply b.ext
  intro i
  apply b.ext
  intro j
  simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hpair, haxis]

/-- A nonzero quadratic form has a nonzero evaluation among the stated tests. -/
theorem exists_nonzero_basis_test (b : Module.Basis ι ℝ V) (Q : QuadraticForm ℝ V)
    (hQ : Q ≠ 0) :
    (∃ i, Q (b i) ≠ 0) ∨ (∃ i j, Q (b i + b j) ≠ 0) := by
  by_contra! h
  exact hQ (quadratic_eq_zero_of_basis_tests b Q h.1 h.2)

end CriticalEmbedding.NewBatch01
