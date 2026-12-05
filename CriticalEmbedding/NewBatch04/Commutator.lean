module

public import CriticalEmbedding.NewBatch04.HardyModel
public import CriticalEmbedding.NewBatch04.WeightBounds
public import CriticalEmbedding.NewBatch04.CompactDegree
public import Mathlib.Tactic.LinearCombination

/-! The Hardy coordinate commutator on complex square-summable multi-indices.
The scalar degree relation identifies the actual operator with a bounded
left factor composed with the compact reciprocal-degree multiplier. -/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

/-- Commutator with the adjoint on the left, as in the Toeplitz argument. -/
def hardyCommutator (j l : Fin m) : HardySpace m →L[ℂ] HardySpace m :=
  (hardyShift j).adjoint.comp (hardyShift l) - (hardyShift l).comp (hardyShift j).adjoint

/-- The degree-independent bounded operator in the factorization. -/
def hardyCommutatorFactor (j l : Fin m) : HardySpace m →L[ℂ] HardySpace m :=
  (if j = l then ContinuousLinearMap.id ℂ (HardySpace m) else 0) -
    (hardyShift l).comp (hardyShift j).adjoint

private theorem diagonal_raised_weights (j : Fin m) (β : HardyIndex m) :
    ((degree (raise j β) : ℂ) + m) *
      ((shiftWeight j (raise j β) : ℂ) ^ 2 - (shiftWeight j β : ℂ) ^ 2) =
      1 - (shiftWeight j β : ℂ) ^ 2 := by
  have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
  have h := diagonal_shift_identity ((β j : ℝ) + 1) ((degree β : ℝ) + m)
    (by positivity) (by positivity)
  have hr : ((degree (raise j β) : ℝ) + m) *
      ((shiftWeight j (raise j β)) ^ 2 - (shiftWeight j β) ^ 2) =
      1 - (shiftWeight j β) ^ 2 := by
    simpa only [degree_raise, Nat.cast_add, Nat.cast_one, shiftWeight, raise_same,
      add_right_comm (degree β : ℝ) 1 (m : ℝ)] using h
  exact_mod_cast hr

private theorem offDiagonal_raised_weights (j l : Fin m) (hjl : j ≠ l) (β : HardyIndex m) :
    ((degree (raise j β) : ℂ) + m) *
      ((shiftWeight j (raise l β) : ℂ) * (shiftWeight l (raise j β) : ℂ) -
        (shiftWeight j β : ℂ) * (shiftWeight l β : ℂ)) =
      -((shiftWeight j β : ℂ) * (shiftWeight l β : ℂ)) := by
  have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
  have h := offDiagonal_shift_identity ((β j : ℝ) + 1) ((β l : ℝ) + 1) ((degree β : ℝ) + m)
    (by positivity) (by positivity) (by positivity)
  have hr : ((degree (raise j β) : ℝ) + m) *
      (shiftWeight j (raise l β) * shiftWeight l (raise j β) -
        shiftWeight j β * shiftWeight l β) = -(shiftWeight j β * shiftWeight l β) := by
    simpa only [degree_raise, Nat.cast_add, Nat.cast_one, shiftWeight,
      raise_other l β hjl, raise_other j β hjl.symm,
      add_right_comm (degree β : ℝ) 1 (m : ℝ)] using h
  exact_mod_cast hr

private theorem boundary_weight (j : Fin m) (α : HardyIndex m) (hj : α j = 0) :
    ((degree α : ℂ) + m) * (shiftWeight j α : ℂ) ^ 2 = 1 := by
  have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
  have hr : ((degree α : ℝ) + m) * (shiftWeight j α) ^ 2 = 1 := by
    simpa [shiftWeight, hj] using
      boundary_shift_identity ((degree α : ℝ) + m) (by positivity)
  exact_mod_cast hr

/-- On degree k, multiplying the commutator by k+m removes its radial decay. -/
theorem hardyCommutator_scaled_single (j l : Fin m) (α : HardyIndex m) (z : ℂ) :
    ((degree α : ℂ) + m) • hardyCommutator j l (lp.single 2 α z) =
      hardyCommutatorFactor j l (lp.single 2 α z) := by
  classical
  simp only [hardyCommutator, hardyCommutatorFactor, sub_apply,
    ContinuousLinearMap.comp_apply]
  by_cases hz : α j = 0
  · rw [hardyShift_adjoint_single_zero j α z hz, map_zero, sub_zero, sub_zero,
      hardyShift_single]
    by_cases he : j = l
    · subst l
      rw [ite_eq_left rfl, ContinuousLinearMap.id_apply, hardyShift_adjoint_single_raise,
        ← lp.single_smul, smul_eq_mul]
      congr 1
      linear_combination z * boundary_weight j α hz
    · have hv : raise l α j = 0 := by simpa [raise_other l α he] using hz
      rw [ite_eq_right he, zero_apply, hardyShift_adjoint_single_zero _ _ _ hv,
        smul_zero]
  · obtain ⟨β, hβ⟩ := exists_raise_eq j α hz
    subst α
    rw [hardyShift_single, hardyShift_adjoint_single_raise j β z,
      hardyShift_single, ← raise_comm j l, hardyShift_adjoint_single_raise]
    by_cases he : j = l
    · subst l
      rw [ite_eq_left rfl, ContinuousLinearMap.id_apply, ← lp.single_sub, ← lp.single_sub,
        ← lp.single_smul, smul_eq_mul]
      congr 1
      linear_combination z * diagonal_raised_weights j β
    · rw [ite_eq_right he, zero_apply, zero_sub, ← lp.single_sub,
        ← lp.single_neg, ← lp.single_smul, smul_eq_mul]
      congr 1
      linear_combination z * offDiagonal_raised_weights j l he β

private theorem degreeWeight_cancel (α : HardyIndex m) (hm : 0 < m) :
    (degreeWeight α : ℂ) * ((degree α : ℂ) + m) = 1 := by
  have h : (degree α : ℝ) + m ≠ 0 := by positivity
  have hr : degreeWeight α * ((degree α : ℝ) + m) = 1 := by
    rw [degreeWeight, one_div, inv_mul_cancel₀ h]
  exact_mod_cast hr

private theorem hardyCommutator_factorization_single (j l : Fin m) (hm : 0 < m)
    (α : HardyIndex m) (z : ℂ) :
    hardyCommutator j l (lp.single 2 α z) =
      hardyCommutatorFactor j l (degreeReciprocal m hm (lp.single 2 α z)) := by
  rw [degreeReciprocal_single, ← smul_eq_mul (degreeWeight α : ℂ) z, lp.single_smul,
    map_smul, ← hardyCommutator_scaled_single j l α z, smul_smul,
    degreeWeight_cancel α hm, one_smul]

/-- Exact factorization of the bounded commutator, with the compact radial
multiplier acting on its input. -/
theorem hardyCommutator_factorization (j l : Fin m) (hm : 0 < m) :
    hardyCommutator j l = (hardyCommutatorFactor j l).comp (degreeReciprocal m hm) := by
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ENNReal) ≠ ⊤)
  intro α
  apply ContinuousLinearMap.ext
  intro z
  exact hardyCommutator_factorization_single j l hm α z

/-- The commutators of the normalized Hardy shifts are compact for every
coordinate pair, with no assumption on their compactness or on a pencil. -/
theorem isCompactOperator_hardyCommutator (j l : Fin m) :
    IsCompactOperator (hardyCommutator j l) := by
  have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
  rw [hardyCommutator_factorization j l hm]
  exact (isCompactOperator_degreeReciprocal m hm).clm_comp (hardyCommutatorFactor j l)

end CriticalEmbedding.NewBatch04
