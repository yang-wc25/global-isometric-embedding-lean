import CriticalEmbedding.NewBatch05.TorusPolynomialDensity

open CriticalEmbedding.Installation.TerminalHaar

example {P : Type*} [Fintype P] (h : C(AngularTorus P, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ),
      ∀ θ : AngularTorus P, |torusPolynomial p θ - h θ| < ε :=
  CriticalEmbedding.NewBatch05.exists_torusPolynomial_uniform_approximation h ε hε

example (h : C(AngularTorus (Fin 0), ℝ)) :
    ∃ p : (((Fin 0 → ℤ) →₀ ℝ) × ((Fin 0 → ℤ) →₀ ℝ)),
      ∀ θ, |torusPolynomial p θ - h θ| < (1 : ℝ) :=
  CriticalEmbedding.NewBatch05.exists_torusPolynomial_uniform_approximation h 1 zero_lt_one

#print axioms CriticalEmbedding.NewBatch05.exists_torusPolynomial_uniform_approximation
