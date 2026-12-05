import CriticalEmbedding.NewBatch10.HermiteWickOperators

/-! # Kernel checks for the polynomial Wick coordinate map -/

open CriticalEmbedding.NewBatch10 CriticalEmbedding.Correction.Phase1 MvPolynomial

#print axioms hermiteWickEquiv
#print axioms hermiteWickEquiv_monomial
#print axioms hermiteWickEquiv_mem_restrictTotalDegree_iff
#print axioms hermiteWickEquiv_X_mul
#print axioms pderiv_hermiteWickEquiv

#check @hermiteWickEquiv
#check @hermiteWickEquiv_monomial
#check @hermiteWickEquiv_mem_restrictTotalDegree_iff
#check @hermiteWickEquiv_X_mul
#check @pderiv_hermiteWickEquiv

-- The empty coordinate set has a vacuum.
example : hermiteWickEquiv (ι := Fin 0) 1 = 1 := by
  simpa [tensorHermiteMode] using
    (hermiteWickEquiv_monomial (ι := Fin 0) (0 : Fin 0 →₀ ℕ))

variable {ι : Type*} [Fintype ι]

-- The first coordinate is fixed. Its square has the vacuum correction.
example (i : ι) :
    hermiteWickEquiv (ι := ι) (X i) = X i ∧
      hermiteWickEquiv (ι := ι) (X i * X i) = X i * X i - 1 := by
  have hv : hermiteWickEquiv (ι := ι) 1 = 1 := by
    simpa [tensorHermiteMode, normalizedHermite, hermiteFactorialNormalizer, hermiteMode_zero] using
      (hermiteWickEquiv_monomial (ι := ι) (0 : ι →₀ ℕ))
  have hx : hermiteWickEquiv (ι := ι) (X i) = X i := by
    simpa only [mul_one, hv, polynomialCreation, pderiv_one, sub_zero] using
      (hermiteWickEquiv_X_mul i (1 : MvPolynomial ι ℂ))
  refine ⟨hx, ?_⟩
  rw [hermiteWickEquiv_X_mul, hx, polynomialCreation, pderiv_X_self]

-- The actual inverse carries the same degree cutoff back.
example (D : ℕ) (P : MvPolynomial ι ℂ) :
    (hermiteWickEquiv (ι := ι)).symm P ∈ restrictTotalDegree ι ℂ D ↔
      P ∈ restrictTotalDegree ι ℂ D := by
  simpa only [LinearEquiv.apply_symm_apply] using
    (hermiteWickEquiv_mem_restrictTotalDegree_iff D ((hermiteWickEquiv (ι := ι)).symm P)).symm
