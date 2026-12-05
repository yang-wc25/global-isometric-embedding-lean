import CriticalEmbedding.NewBatch07.Sublevel.BivariateSpecialization

namespace CriticalEmbedding.NewBatch07.Sublevel

open MvPolynomial

/-- Specializing the remaining coordinates bounds both the degree in the
outer variable and the degree of every coefficient in the inner variable by
the total degree of the original polynomial. -/
theorem partialEvalBivariate_natDegrees_le_totalDegree
    {R S : Type*} [CommSemiring R] [CommSemiring S] {k : ℕ}
    (Q : MvPolynomial (Fin (k + 2)) R) (φ : R →+* S) (v : Fin k → S) :
    (partialEvalBivariate Q φ v).natDegree ≤ Q.totalDegree ∧
      ∀ j, ((partialEvalBivariate Q φ v).coeff j).natDegree ≤ Q.totalDegree := by
  let O := finSuccEquiv R (k + 1) Q
  constructor
  · calc
      (partialEvalBivariate Q φ v).natDegree
          ≤ (O.map (finSuccEquiv R k).toRingHom).natDegree := Polynomial.natDegree_map_le
      _ ≤ O.natDegree := Polynomial.natDegree_map_le
      _ = Q.degreeOf 0 := natDegree_finSuccEquiv Q
      _ ≤ Q.totalDegree := degreeOf_le_totalDegree Q 0
  · intro j
    have hcoeff : (partialEvalBivariate Q φ v).coeff j =
        (finSuccEquiv R k (O.coeff j)).map (MvPolynomial.eval₂Hom φ v) := by
      apply Polynomial.ext
      intro i
      rw [Polynomial.coeff_map, MvPolynomial.coe_eval₂Hom]
      exact coeff_partialEvalBivariate Q φ v j i
    rw [hcoeff]
    calc
      ((finSuccEquiv R k (O.coeff j)).map (MvPolynomial.eval₂Hom φ v)).natDegree
          ≤ (finSuccEquiv R k (O.coeff j)).natDegree := Polynomial.natDegree_map_le
      _ = (O.coeff j).degreeOf 0 := natDegree_finSuccEquiv _
      _ ≤ Q.degreeOf (0 : Fin (k + 1)).succ := degreeOf_coeff_finSuccEquiv Q 0 j
      _ ≤ Q.totalDegree := degreeOf_le_totalDegree Q _

end CriticalEmbedding.NewBatch07.Sublevel
