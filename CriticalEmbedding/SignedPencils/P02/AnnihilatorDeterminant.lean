import CriticalEmbedding.SignedPencils.P02.AdjugateAnnihilator
import CriticalEmbedding.SignedPencils.P02.Algebra
import CriticalEmbedding.SignedPencils.P02.DeterminantBounds

/-!
# The integer annihilator on a singular-value gap

The fixed manuscript at lines 1813–1836 takes a coefficient identity
of exterior-power series and obtains the same explicit integer determinant
in every coefficient ring.  The geometric construction of the two bundles
and their series is a separate input: this file proves the complete
algebraic passage from those series to the annihilator.
-/

namespace CriticalEmbedding.SignedPencils.P02

open Matrix PowerSeries

variable {R : Type*} [CommRing R]

/-- The integer gap determinant annihilates the reduced line class whenever
the actual small-bundle exterior-power series obey their factorization
and rank truncation identities.  No torsion cancellation is involved. -/
theorem gapDeterminant_annihilates (ell : R) (h : ell ^ 2 = 1)
    (n j : ℕ) (smallKernel smallCokernel : PowerSeries R)
    (hfactor : smallCokernel = smallKernel * lineRatio ell ^ n)
    (hker : ∀ q, j < q → coeff q smallKernel = 0)
    (hcoker : ∀ q, j < q → coeff q smallCokernel = 0)
    (hzero : coeff 0 smallKernel = 1) :
    (gapDeterminant n j : R) * (ell - 1) = 0 := by
  let A : Matrix (Fin (j + 1)) (Fin (j + 1)) R :=
    (gapMatrix n j).map (fun z : ℤ => (z : R))
  let v : Fin (j + 1) → R := fun q => coeff q.val smallKernel
  have hrows : ∀ i, ∑ q, A i q * (ell - 1) * v q = 0 := by
    intro i
    simp only [A, v, gapMatrix, gapIndex, Matrix.map_apply, Int.cast_natCast]
    rw [Fin.sum_univ_eq_sum_range (fun q : ℕ =>
      (gapCoefficient n (j + 1 + i.val - q) : R) * (ell - 1) * coeff q smallKernel)]
    exact
      gap_row_relation ell h n j i.val smallKernel smallCokernel hfactor hker hcoker
  have hdet := det_annihilates_of_row_relations A (ell - 1) v 0 hrows hzero
  simpa only [A, gapDeterminant, ← Int.cast_det] using hdet

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.gapDeterminant_annihilates
