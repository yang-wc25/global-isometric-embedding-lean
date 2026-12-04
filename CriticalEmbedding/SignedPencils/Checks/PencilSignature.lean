import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Rank

namespace SignedPencilScratch

/-- Projective dimension of the test plane in the real pencil obstruction. -/
noncomputable def pencilTestDim (c n : ℕ) : ℕ :=
  ⌈8 * (c : ℝ) ^ 3 * (Real.log (3 * (n : ℝ)) / Real.log 2) +
      8 * (c : ℝ) ^ 2 * (Real.log ((c : ℝ) + 1) / Real.log 2)⌉₊ + 20

universe u

/-- Statement of manuscript lines 1622–1634, quantified over every real test plane. -/
def RealPencilHighCorankClaim : Prop :=
  ∀ (n c : ℕ), 1 ≤ c → c ≤ n →
    ∀ (V : Type u) [AddCommGroup V] [Module ℝ V]
      (A : V →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (D : Submodule ℝ V),
      Module.finrank ℝ D = pencilTestDim c n + 1 →
      ∃ v : D, v ≠ 0 ∧ (A (v : V)).rank + c ≤ n

/-- The positive dimension equality already gives finite dimensionality of the test plane. -/
theorem finiteDimensional_testPlane_of_finrank {V : Type u} [AddCommGroup V] [Module ℝ V]
    {c n : ℕ} (D : Submodule ℝ V) (hD : Module.finrank ℝ D = pencilTestDim c n + 1) :
    FiniteDimensional ℝ D :=
  FiniteDimensional.of_finrank_eq_succ hD

#check pencilTestDim
#check RealPencilHighCorankClaim
#print axioms finiteDimensional_testPlane_of_finrank

end SignedPencilScratch
