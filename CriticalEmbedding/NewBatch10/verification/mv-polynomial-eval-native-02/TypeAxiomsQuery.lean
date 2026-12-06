import CriticalEmbedding.NewBatch10.MvPolynomialEval

open scoped BigOperators

set_option pp.deepTerms true

#check (@CriticalEmbedding.NewBatch10.hasFDerivAt_mvPolynomial_eval :
  ∀ {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : MvPolynomial ι ℂ) (z : ι → X → ℂ) (z' : ι → X →L[ℝ] ℂ) (x : X),
    (∀ i, HasFDerivAt (z i) (z' i) x) →
      HasFDerivAt (fun y ↦ MvPolynomial.eval (fun i ↦ z i y) P)
        (∑ i, MvPolynomial.eval (fun j ↦ z j x) (MvPolynomial.pderiv i P) • z' i) x)

#print CriticalEmbedding.NewBatch10.hasFDerivAt_mvPolynomial_eval
#print axioms CriticalEmbedding.NewBatch10.hasFDerivAt_mvPolynomial_eval
