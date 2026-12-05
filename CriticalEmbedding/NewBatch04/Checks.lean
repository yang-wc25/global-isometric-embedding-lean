module

public import CriticalEmbedding.NewBatch04.Commutator

/-! Independent checks of the constant layer, the unilateral shift, and the
axioms of the complex-Hilbert-space compactness theorem. -/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

/-- A constant monomial contributes exactly Kronecker delta divided by m.
In particular it survives on the diagonal even though no predecessor exists. -/
theorem hardyCommutator_constant {m : ℕ} (j l : Fin m) (z : ℂ) :
    hardyCommutator j l (lp.single 2 (0 : HardyIndex m) z) =
      if j = l then lp.single 2 0 ((m : ℂ)⁻¹ * z) else 0 := by
  have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
  have hn : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h := hardyCommutator_scaled_single j l (0 : HardyIndex m) z
  simp only [degree, Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, zero_add,
    hardyCommutatorFactor, sub_apply, ContinuousLinearMap.comp_apply,
    hardyShift_adjoint_single_zero j 0 z rfl, map_zero, sub_zero] at h
  by_cases hjl : j = l
  · rw [ite_eq_left hjl] at h ⊢
    rw [ContinuousLinearMap.id_apply] at h
    have hc := congrArg (fun x : HardySpace m => (m : ℂ)⁻¹ • x) h
    rw [← smul_eq_mul (m : ℂ)⁻¹ z, lp.single_smul]
    simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using hc
  · rw [ite_eq_right hjl, zero_apply] at h
    rw [ite_eq_right hjl]
    exact (smul_eq_zero.mp h).resolve_left hn

private theorem shiftWeight_oneCoordinate (α : HardyIndex 1) :
    shiftWeight (0 : Fin 1) α = 1 := by
  have hn : (α 0 : ℝ) + 1 ≠ 0 := by positivity
  simp [shiftWeight, degree, div_self hn]

/-- Every positive-degree monomial lies in the kernel of the disk commutator. -/
theorem hardyCommutator_fin_one_raised (α : HardyIndex 1) (z : ℂ) :
    hardyCommutator (0 : Fin 1) 0 (lp.single 2 (raise 0 α) z) = 0 := by
  simp only [hardyCommutator, sub_apply, ContinuousLinearMap.comp_apply,
    hardyShift_single, hardyShift_adjoint_single_raise, shiftWeight_oneCoordinate,
    Complex.ofReal_one, one_mul, sub_self]

/-- For one complex coordinate the commutator is the rank-one projection
onto the constant monomial. The target is an actual bounded linear map. -/
theorem hardyCommutator_fin_one :
    hardyCommutator (0 : Fin 1) 0 =
      (lp.singleContinuousLinearMap ℂ (fun _ : HardyIndex 1 => ℂ) 2 0).comp
        (lp.evalCLM ℂ (fun _ : HardyIndex 1 => ℂ) 2 0) := by
  apply lp.ext_continuousLinearMap (by norm_num)
  intro α
  apply ContinuousLinearMap.ext
  intro z
  change hardyCommutator (0 : Fin 1) 0 (lp.single 2 α z) =
    lp.single 2 (0 : HardyIndex 1) ((lp.single 2 α z : HardySpace 1) 0)
  by_cases hα : α 0 = 0
  · have hz : α = 0 := by
      funext i
      change α i = 0
      simpa only [Fin.eq_zero i] using hα
    subst α
    simp [hardyCommutator_constant]
  · obtain ⟨β, he⟩ := exists_raise_eq 0 α hα
    have hn : (0 : HardyIndex 1) ≠ α := by
      intro h
      exact hα ((congrFun h 0).symm)
    rw [lp.single_apply_ne 2 _ _ hn, lp.single_zero, ← he, hardyCommutator_fin_one_raised]

#check @hardyCommutator_factorization
#check @isCompactOperator_hardyCommutator
#check @hardyCommutator_constant
#check hardyCommutator_fin_one

#print axioms hardyCommutator_scaled_single
#print axioms hardyCommutator_factorization
#print axioms isCompactOperator_hardyCommutator
#print axioms hardyCommutator_constant
#print axioms hardyCommutator_fin_one

end CriticalEmbedding.NewBatch04
