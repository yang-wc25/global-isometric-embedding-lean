import CriticalEmbedding.NewBatch06.PhysicalCompatibilityChart
import CriticalEmbedding.NewBatch06.PhysicalPairRestriction
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! # Left-pair restriction of a real-linear physical right table

The same two real left vectors restrict each real right input. Complexifying
at a right pair commutes with this restriction, so its two columns can be
used both in the physical compatibility chart and in the Hermitian Gram.
-/

open Matrix

namespace CriticalEmbedding.NewBatch06

variable {ι κ W : Type*} [Fintype κ] [AddCommGroup W] [Module ℝ W]

/-- Evaluate the two real left columns without changing the real-linear right input. -/
noncomputable def restrictPhysicalLeftPair (M : W →ₗ[ℝ] Matrix ι κ ℝ) (a c : κ → ℝ) :
    W →ₗ[ℝ] Matrix ι (Fin 2) ℝ :=
  (mulRightLinearMap ι ℝ (fun k j => ![a, c] j k : Matrix κ (Fin 2) ℝ)).comp M

/-- Complexification at the same two right vectors commutes with evaluation
on the same ordered pair of real left vectors. -/
theorem physicalRightColumns_restrictPhysicalLeftPair (M : W →ₗ[ℝ] Matrix ι κ ℝ)
    (b : Fin 2 → W) (a c : κ → ℝ) :
    physicalRightColumns (restrictPhysicalLeftPair M a c) b =
      columnsOfRealImag (M (b 0)) (M (b 1)) * realPairColumns a c := by
  let L : Matrix κ (Fin 2) ℝ := fun k j => ![a, c] j k
  have happly (w : W) : restrictPhysicalLeftPair M a c w = M w * L := rfl
  simp only [physicalRightColumns, happly]
  ext k j : 1
  apply Complex.ext <;>
    simp [columnsOfRealImag, realPairColumns, Matrix.mul_apply, L] <;> rfl

end CriticalEmbedding.NewBatch06
