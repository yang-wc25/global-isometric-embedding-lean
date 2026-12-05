module

public import CriticalEmbedding.Coefficients.Continuation.RectangularSchurNormal
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The parameter space of an ordinary pivot chart has codimension four in the
actual affine angular domain, and codimension five before projectivization. -/

public section

open Module CriticalEmbedding.Coefficients.Continuation
open scoped Matrix.Norms.Frobenius

namespace CriticalEmbedding.NewBatch01

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Rank-nullity for the given surjective Schur differential, together with the
three actual pivot blocks, gives the dimension of the ordinary chart domain. -/
theorem ordinary_host_dimension_add_four {r : ℕ} (hr : 2 ≤ r)
    (T : E →L[ℝ] Matrix (Fin r) (Fin r) ℝ) (ht : Function.Surjective T) :
    finrank ℝ (RectPivotData (r - 2) 2 2 × (Fin (finrank ℝ T.ker) → ℝ)) + 4 = finrank ℝ E := by
  have hblock (a b : ℕ) : finrank ℝ (RectBlock a b) = a * b := by
    change finrank ℝ (Matrix (Fin a) (Fin b) ℝ) = a * b
    simp [Module.finrank_matrix]
  have hk : r - 2 + 2 = r := Nat.sub_add_cancel hr
  have hp : finrank ℝ (RectPivotData (r - 2) 2 2) + 4 = r * r := by
    let k := r - 2
    change finrank ℝ (RectBlock k k × (RectBlock k 2 × RectBlock 2 k)) + 4 = r * r
    rw [Module.finrank_prod, Module.finrank_prod, hblock, hblock, hblock]
    calc
      k * k + (k * 2 + 2 * k) + 4 = (k + 2) * (k + 2) := by ring
      _ = r * r := congrArg (fun n : ℕ => n * n) hk
  have hn := T.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ht, finrank_top] at hn
  have hm : finrank ℝ (Matrix (Fin r) (Fin r) ℝ) = r * r := hblock r r
  rw [hm] at hn
  rw [Module.finrank_prod, Module.finrank_fin_fun]
  omega

/-- Passing from the affine chart to the original homogeneous angular space
accounts for the one radial dimension of the specified projective chart. -/
theorem ordinary_host_dimension_add_five {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℕ} (hr : 2 ≤ r) (T : E →L[ℝ] Matrix (Fin r) (Fin r) ℝ) (ht : Function.Surjective T)
    (e : (ℝ × E) ≃L[ℝ] X) :
    finrank ℝ (RectPivotData (r - 2) 2 2 × (Fin (finrank ℝ T.ker) → ℝ)) + 5 = finrank ℝ X := by
  have he := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at he
  have h := ordinary_host_dimension_add_four hr T ht
  omega

end CriticalEmbedding.NewBatch01
