module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The actual diagonal transport in the integer election

Manuscript lines 1173–1185 transport the enlarged sparse equations by an
invertible diagonal matrix. These identities preserve the same Gram matrix,
including a fixed nonzero right-hand side. They do not by themselves assert
that arbitrary rescalings preserve a named public-sum template.
-/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Matrix

variable {K A V : Type*} [Field K] [Fintype A] [Fintype V] [DecidableEq V]

def rescaleSampling (P : Matrix A V K) (s : V → K) : Matrix A V K :=
  P * diagonal s

def rescaleForm (D : Matrix V V K) (s : V → K) : Matrix V V K :=
  diagonal (fun i => (s i)⁻¹) * D * diagonal (fun i => (s i)⁻¹)

private theorem diagonalScaleCancellation (s : V → K) (hs : ∀ i, s i ≠ 0) :
    diagonal s * diagonal (fun i => (s i)⁻¹) = 1 ∧
      diagonal (fun i => (s i)⁻¹) * diagonal s = 1 := by
  constructor
  · rw [diagonal_mul_diagonal]
    have heq : (fun i => s i * (s i)⁻¹) = fun _ => (1 : K) :=
      funext fun i => mul_inv_cancel₀ (hs i)
    rw [heq, diagonal_one]
  · rw [diagonal_mul_diagonal]
    have heq : (fun i => (s i)⁻¹ * s i) = fun _ => (1 : K) :=
      funext fun i => inv_mul_cancel₀ (hs i)
    rw [heq, diagonal_one]

/-- The sampling and coefficient transports leave the actual full Gram matrix equal. -/
theorem gramAfterNumericalRescaling (P : Matrix A V K) (D : Matrix V V K)
    (s : V → K) (hs : ∀ i, s i ≠ 0) :
    rescaleSampling P s * rescaleForm D s * (rescaleSampling P s).transpose =
      P * D * P.transpose := by
  obtain ⟨hST, hTS⟩ := diagonalScaleCancellation s hs
  calc
    rescaleSampling P s * rescaleForm D s * (rescaleSampling P s).transpose =
        P * (diagonal s * diagonal (fun i => (s i)⁻¹)) * D *
          (diagonal (fun i => (s i)⁻¹) * diagonal s) * P.transpose := by
      simp only [rescaleSampling, rescaleForm, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    _ = P * D * P.transpose := by rw [hST, hTS]; simp

/-- Entrywise support is unchanged under the same nonzero diagonal rescaling. -/
theorem rescaleFormEntryZero (D : Matrix V V K) (s : V → K) (hs : ∀ i, s i ≠ 0)
    (i j : V) : rescaleForm D s i j = 0 ↔ D i j = 0 := by
  simp [rescaleForm, diagonal_mul, mul_diagonal, hs i, hs j]

/-- The ordinary-transpose symmetry used over both the real and complex fields is retained. -/
theorem rescaleFormSymmetric (D : Matrix V V K) (hD : D.transpose = D) (s : V → K) :
    (rescaleForm D s).transpose = rescaleForm D s := by
  simp [rescaleForm, transpose_mul, diagonal_transpose, hD, Matrix.mul_assoc]

private theorem inverseDiagonalDetNeZero (s : V → K) (hs : ∀ i, s i ≠ 0) :
    (diagonal (fun i => (s i)⁻¹)).det ≠ 0 := by
  rw [det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hs i)

/-- The rank stratum of the formal coefficient matrix is exactly preserved. -/
theorem rescaleFormRank (D : Matrix V V K) (s : V → K) (hs : ∀ i, s i ≠ 0) :
    (rescaleForm D s).rank = D.rank := by
  have hd := inverseDiagonalDetNeZero s hs
  rw [rescaleForm, rank_mul_eq_left_of_det_ne_zero _ _ hd,
    rank_mul_eq_right_of_det_ne_zero _ _ hd]

/-- The rank of the same sampling array is also preserved. -/
theorem rescaleSamplingRank (P : Matrix A V K) (s : V → K) (hs : ∀ i, s i ≠ 0) :
    (rescaleSampling P s).rank = P.rank := by
  apply rank_mul_eq_left_of_det_ne_zero
  rw [det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hs i

/-- This transport includes affine Gram equations with any fixed right-hand side. -/
theorem numericalRescalingFixedGramIff (P : Matrix A V K) (D : Matrix V V K)
    (s : V → K) (hs : ∀ i, s i ≠ 0) (H : Matrix A A K) :
    rescaleSampling P s * rescaleForm D s * (rescaleSampling P s).transpose = H ↔
      P * D * P.transpose = H := by
  rw [gramAfterNumericalRescaling P D s hs]

#print axioms gramAfterNumericalRescaling
#print axioms rescaleFormEntryZero
#print axioms rescaleFormSymmetric
#print axioms rescaleFormRank
#print axioms rescaleSamplingRank
#print axioms numericalRescalingFixedGramIff

end CriticalEmbedding.Coefficients.Continuation
