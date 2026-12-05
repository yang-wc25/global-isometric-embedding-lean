module

public import CriticalEmbedding.NewBatch04.L2Operators
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Pi.Interval

/-! The normalized monomial coefficient model at manuscript lines 1684–1698. -/

@[expose] public section
noncomputable section

namespace CriticalEmbedding.NewBatch04

abbrev HardyIndex (m : ℕ) := Fin m → ℕ
abbrev HardySpace (m : ℕ) := L2 (HardyIndex m)

variable {m : ℕ}

def degree (α : HardyIndex m) : ℕ := ∑ i, α i

def raise (j : Fin m) (α : HardyIndex m) : HardyIndex m := α + Pi.single j 1

theorem coord_le_degree (α : HardyIndex m) (j : Fin m) : α j ≤ degree α :=
  Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem finite_degree_le (k : ℕ) : {α : HardyIndex m | degree α ≤ k}.Finite := by
  apply (Set.finite_Iic (fun _ : Fin m => k)).subset
  intro α hα i
  exact (coord_le_degree α i).trans hα

@[simp] theorem raise_same (j : Fin m) (α : HardyIndex m) : raise j α j = α j + 1 := by
  simp [raise]

@[simp] theorem raise_other (j : Fin m) (α : HardyIndex m) {l : Fin m} (h : l ≠ j) :
    raise j α l = α l := by simp [raise, Pi.single_eq_of_ne h]

@[simp] theorem degree_raise (j : Fin m) (α : HardyIndex m) :
    degree (raise j α) = degree α + 1 := by
  simp [degree, raise, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]

theorem raise_injective (j : Fin m) : Function.Injective (raise j) := by
  intro α β h
  exact add_right_cancel h

theorem raise_comm (j l : Fin m) (α : HardyIndex m) : raise j (raise l α) = raise l (raise j α) := by
  simp only [raise, add_right_comm]

/-- Every positive exponent in the selected coordinate has a unique predecessor. -/
theorem exists_raise_eq (j : Fin m) (α : HardyIndex m) (h : α j ≠ 0) :
    ∃ β, raise j β = α := by
  refine ⟨Function.update α j (α j - 1), ?_⟩
  funext i
  by_cases hi : i = j
  · subst i
    simp only [raise_same, Function.update_self]
    omega
  · simp [raise_other j _ hi, Function.update_of_ne hi]

def shiftWeight (j : Fin m) (α : HardyIndex m) : ℝ :=
  Real.sqrt (((α j : ℝ) + 1) / ((degree α : ℝ) + m))

theorem shiftWeight_nonneg (j : Fin m) (α : HardyIndex m) : 0 ≤ shiftWeight j α :=
  Real.sqrt_nonneg _

theorem shiftWeight_le_one (j : Fin m) (α : HardyIndex m) : shiftWeight j α ≤ 1 := by
  have hm : 1 ≤ m := by have := j.isLt; omega
  have hdm : (0 : ℝ) < (degree α : ℝ) + m := by positivity
  rw [shiftWeight, Real.sqrt_le_one, div_le_one hdm]
  exact_mod_cast Nat.add_le_add (coord_le_degree α j) hm

theorem norm_shiftWeight_le (j : Fin m) (α : HardyIndex m) : ‖(shiftWeight j α : ℂ)‖ ≤ 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (shiftWeight_nonneg j α)]
    using shiftWeight_le_one j α

/-- The bounded Hardy coordinate multiplication operator on normalized monomial coefficients. -/
def hardyShift (j : Fin m) : HardySpace m →L[ℂ] HardySpace m :=
  (coordinateEmbedding ⟨raise j, raise_injective j⟩).toContinuousLinearMap.comp
    (weightedDiagonal (fun α => (shiftWeight j α : ℂ)) 1 zero_le_one (norm_shiftWeight_le j))

theorem hardyShift_single (j : Fin m) (α : HardyIndex m) (z : ℂ) :
    hardyShift j (lp.single 2 α z) = lp.single 2 (raise j α) ((shiftWeight j α : ℂ) * z) := by
  unfold hardyShift
  rw [ContinuousLinearMap.comp_apply, weightedDiagonal_single]
  exact coordinateEmbedding_single _ _ _

theorem hardyShift_adjoint_apply (j : Fin m) (y : HardySpace m) (α : HardyIndex m) :
    ((hardyShift j).adjoint y) α = (shiftWeight j α : ℂ) * y (raise j α) := by
  have h := (hardyShift j).adjoint_inner_right (lp.single 2 α (1 : ℂ)) y
  rw [hardyShift_single, lp.inner_single_left, lp.inner_single_left] at h
  simpa [RCLike.inner_apply', mul_comm] using h

theorem hardyShift_adjoint_single_raise (j : Fin m) (α : HardyIndex m) (z : ℂ) :
    (hardyShift j).adjoint (lp.single 2 (raise j α) z) =
      lp.single 2 α ((shiftWeight j α : ℂ) * z) := by
  apply lp.ext
  funext β
  rw [hardyShift_adjoint_apply]
  by_cases h : β = α
  · subst β
    simp
  · simp [lp.single_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne ((raise_injective j).ne h)]

theorem hardyShift_adjoint_single_zero (j : Fin m) (α : HardyIndex m) (z : ℂ) (h : α j = 0) :
    (hardyShift j).adjoint (lp.single 2 α z) = 0 := by
  apply lp.ext
  funext β
  have hβ : raise j β ≠ α := by
    intro heq
    have he := congrFun heq j
    simp [h] at he
  simp [hardyShift_adjoint_apply, lp.single_apply, Pi.single_eq_of_ne hβ]

private theorem shiftWeight_swap (j l : Fin m) (α : HardyIndex m) :
    shiftWeight j (raise l α) * shiftWeight l α =
      shiftWeight l (raise j α) * shiftWeight j α := by
  by_cases h : j = l
  · subst l
    rfl
  · simp only [shiftWeight, raise_other l α h, raise_other j α (Ne.symm h), degree_raise]
    have hji : 0 ≤ (α j : ℝ) + 1 := by positivity
    have hli : 0 ≤ (α l : ℝ) + 1 := by positivity
    simp only [Real.sqrt_div hji, Real.sqrt_div hli]
    simp only [div_eq_mul_inv]
    ac_rfl

/-- The coordinate multipliers on the normalized Hardy coefficient space commute. -/
theorem hardyShift_comp_comm (j l : Fin m) :
    (hardyShift j).comp (hardyShift l) = (hardyShift l).comp (hardyShift j) := by
  apply lp.ext_continuousLinearMap (by norm_num)
  intro α
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, hardyShift_single]
  rw [raise_comm]
  congr 1
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, shiftWeight_swap]

/-- The corresponding Hilbert adjoints commute as well. -/
theorem hardyShift_adjoint_comp_comm (j l : Fin m) :
    (hardyShift j).adjoint.comp (hardyShift l).adjoint =
      (hardyShift l).adjoint.comp (hardyShift j).adjoint := by
  simpa only [ContinuousLinearMap.adjoint_comp] using
    congrArg (fun A : HardySpace m →L[ℂ] HardySpace m => A.adjoint) (hardyShift_comp_comm l j)

end CriticalEmbedding.NewBatch04
