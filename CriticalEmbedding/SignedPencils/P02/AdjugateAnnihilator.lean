import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Annihilators from a finite system of row relations

This is the adjugate step of the fixed manuscript at lines 1827–1836.
The coefficient ring can have torsion and zero divisors.  In particular,
neither invertibility of the determinant nor cancellation of 2 is used.
-/

namespace CriticalEmbedding.SignedPencils.P02

open Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Applying the adjugate to a homogeneous system annihilates each coordinate. -/
theorem det_mul_eq_zero_of_mulVec_eq_zero
    (A : Matrix ι ι R) (v : ι → R) (h : A *ᵥ v = 0) (i : ι) :
    A.det * v i = 0 := by
  simpa [Matrix.adjugate_mul, Matrix.smul_mulVec] using
    congr((A.adjugate *ᵥ $h) i)

/-- If one coefficient is 1, the determinant annihilates the common factor
in a system of row relations.  In the application that coefficient is
the class of the zeroth exterior power of the small kernel bundle. -/
theorem det_annihilates_of_row_relations
    (A : Matrix ι ι R) (z : R) (v : ι → R) (i₀ : ι)
    (hrows : ∀ i, ∑ q, A i q * z * v q = 0) (hunit : v i₀ = 1) :
    A.det * z = 0 := by
  have h : A *ᵥ (fun q => z * v q) = 0 := by
    ext i
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_assoc] using hrows i
  have hdet := det_mul_eq_zero_of_mulVec_eq_zero A (fun q => z * v q) h i₀
  simpa only [hunit, mul_one] using hdet

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.det_mul_eq_zero_of_mulVec_eq_zero
#print axioms CriticalEmbedding.SignedPencils.P02.det_annihilates_of_row_relations
