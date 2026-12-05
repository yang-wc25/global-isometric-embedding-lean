module

public import CriticalEmbedding.NewBatch04.PolynomialHardy

/-! The normalized partial derivative of a polynomial monomial in the Hardy coefficient space. -/

@[expose] public section
noncomputable section

namespace CriticalEmbedding.NewBatch04

theorem polynomialHardy_pderiv_monomial {m : ℕ} (j : Fin m) (α : Fin m →₀ ℕ) (c : ℂ) :
    polynomialHardy m (MvPolynomial.pderiv j (MvPolynomial.monomial α c)) =
      ((degree (hardyExponentEquiv m α) + (m - 1) : ℕ) : ℂ) •
        (hardyShift j).adjoint (polynomialHardy m (MvPolynomial.monomial α c)) := by
  classical
  rw [MvPolynomial.pderiv_monomial, polynomialHardy_monomial, polynomialHardy_monomial]
  by_cases hj : α j = 0
  · have ha : hardyExponentEquiv m α j = 0 := hj
    rw [hj, Nat.cast_zero, mul_zero, mul_zero, lp.single_zero,
      hardyShift_adjoint_single_zero j _ _ ha, smul_zero]
  · let β := α - Finsupp.single j 1
    let b := hardyExponentEquiv m β
    have hβ : β + Finsupp.single j 1 = α := Finsupp.sub_add_single_one_cancel hj
    have ha : hardyExponentEquiv m α = raise j b := by
      calc
        _ = hardyExponentEquiv m (β + Finsupp.single j 1) := congrArg (hardyExponentEquiv m) hβ.symm
        _ = _ := hardyExponentEquiv_add_single j β
    have hjb : α j = b j + 1 := by
      calc
        α j = hardyExponentEquiv m α j := rfl
        _ = raise j b j := congrFun ha j
        _ = b j + 1 := raise_same j b
    have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    have hdeg : degree b + 1 + (m - 1) = degree b + m := by omega
    have hdpos : 0 < (degree b : ℝ) + m := by positivity
    have hw : ((degree b + m : ℕ) : ℝ) * shiftWeight j b ^ 2 = ((b j + 1 : ℕ) : ℝ) := by
      push_cast
      rw [shiftWeight, Real.sq_sqrt (by positivity)]
      field_simp [hdpos.ne']
    have hwc : ((degree b + m : ℕ) : ℂ) * (shiftWeight j b : ℂ) ^ 2 = ((b j + 1 : ℕ) : ℂ) := by
      exact_mod_cast hw
    change lp.single (E := fun _ : HardyIndex m => ℂ) 2 b ((hardyMonomialNorm b : ℂ) * (c * (α j : ℂ))) = _
    rw [ha, hardyMonomialNorm_raise, hardyShift_adjoint_single_raise, degree_raise, hdeg,
      ← lp.single_smul, smul_eq_mul]
    apply congrArg (lp.single (E := fun _ : HardyIndex m => ℂ) 2 b)
    rw [hjb, ← hwc, Complex.ofReal_mul]
    ring

end CriticalEmbedding.NewBatch04
