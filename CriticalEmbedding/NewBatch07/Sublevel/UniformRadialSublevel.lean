import CriticalEmbedding.NewBatch07.Sublevel.BivariateSpecializationDegree
import CriticalEmbedding.NewBatch07.Sublevel.BivariateCoefficientSublevel

/-!
# Uniform rectangular sublevels after fixing the remaining variables

A coefficient whose two exponents exhaust the total degree has the same
value for every choice of the remaining coordinates. Its lower bound at
the zero tail therefore gives one area estimate for every such choice.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open MeasureTheory Set

/-- A positive floor on a single top coefficient at the zero tail controls
the rectangular sublevel area uniformly in all tail coordinates and thresholds. -/
theorem volume_partialEvalBivariate_sublevel_le_uniform
    {k n i j : ℕ} {Rx Ry c : ℝ}
    (Q : MvPolynomial (Fin (k + 2)) ℝ)
    (hdeg : Q.totalDegree ≤ n) (hij : j + i = n) (hn : 0 < n)
    (hRx : 0 < Rx) (hRy : 0 < Ry) (hc : 0 < c)
    (hcoeff : c ≤ |((partialEvalBivariate Q (RingHom.id ℝ)
      (0 : Fin k → ℝ)).coeff j).coeff i|) :
    ∀ v : Fin k → ℝ, ∀ t : ℝ, 0 ≤ t →
      (volume.prod volume)
        {z : ℝ × ℝ | z ∈ Icc (-Rx) Rx ×ˢ Icc (-Ry) Ry ∧
          |MvPolynomial.eval (Fin.cons z.2 (Fin.cons z.1 v)) Q| ≤ t} ≤
        ENNReal.ofReal
          ((bivariateCoefficientLengthConstant n Rx Ry / c) ^
            (((2 * n : ℕ) : ℝ)⁻¹) * t ^ (((2 * n : ℕ) : ℝ)⁻¹)) := by
  intro v t ht
  let p := partialEvalBivariate Q (RingHom.id ℝ) v
  obtain ⟨houter, hinner⟩ := partialEvalBivariate_natDegrees_le_totalDegree Q (RingHom.id ℝ) v
  have hfloor : c ≤ |(p.coeff j).coeff i| := by
    change c ≤ |((partialEvalBivariate Q (RingHom.id ℝ) v).coeff j).coeff i|
    rw [← coeff_partialEvalBivariate_eq_of_totalDegree_le Q j i (hdeg.trans_eq hij.symm)
      (RingHom.id ℝ) (0 : Fin k → ℝ) v]
    exact hcoeff
  have heval (z : ℝ × ℝ) : bivariatePolynomialEval p z =
      MvPolynomial.eval (Fin.cons z.2 (Fin.cons z.1 v)) Q :=
    eval_partialEvalBivariate Q (RingHom.id ℝ) v z.1 z.2
  simpa only [heval] using volume_bivariate_polynomial_sublevel_le p
    (houter.trans hdeg) ((hinner j).trans hdeg) hn hRx hRy hc ht hfloor

end CriticalEmbedding.NewBatch07.Sublevel
