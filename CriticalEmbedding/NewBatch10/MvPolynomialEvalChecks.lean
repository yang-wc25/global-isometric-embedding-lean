module

import CriticalEmbedding.NewBatch10.MvPolynomialEval

example (x : ℂ) :
    HasFDerivAt (fun y : ℂ ↦ y * star y)
      (star x • ContinuousLinearMap.id ℝ ℂ +
        x • Complex.conjCLE.toContinuousLinearMap) x
    := by
  let coord : Fin 2 → ℂ →L[ℝ] ℂ := fun i ↦
    if i = 0 then ContinuousLinearMap.id ℝ ℂ else Complex.conjCLE.toContinuousLinearMap
  have h := CriticalEmbedding.NewBatch10.hasFDerivAt_mvPolynomial_eval
    (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1)
    (fun i y ↦ coord i y) coord x (fun i ↦ (coord i).hasFDerivAt)
  rw [Fin.sum_univ_two] at h
  simpa [coord, MvPolynomial.pderiv_mul] using h

set_option pp.deepTerms true in
#check @CriticalEmbedding.NewBatch10.hasFDerivAt_mvPolynomial_eval
#print axioms CriticalEmbedding.NewBatch10.hasFDerivAt_mvPolynomial_eval
