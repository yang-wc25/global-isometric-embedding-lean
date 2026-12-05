module

public import CriticalEmbedding.NewBatch04.HardyModel
public import Mathlib.Data.Nat.Factorial.Basic

/-! Factorial normalization of an ordinary monomial in the Hardy coefficient model. -/

@[expose] public section
noncomputable section

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

/-- The positive coefficient of the unnormalized monomial with exponent `a`. -/
def hardyMonomialNorm (a : HardyIndex m) : ℝ :=
  Real.sqrt (((∏ i, (a i).factorial : ℕ) : ℝ) * ((m - 1).factorial : ℝ) /
    ((degree a + (m - 1)).factorial : ℝ))

theorem hardyMonomialNorm_pos (a : HardyIndex m) : 0 < hardyMonomialNorm a := by
  apply Real.sqrt_pos.mpr
  apply div_pos
  · apply mul_pos
    · exact_mod_cast Finset.prod_pos (s := Finset.univ) fun i _ => Nat.factorial_pos (a i)
    · exact_mod_cast Nat.factorial_pos (m - 1)
  · exact_mod_cast Nat.factorial_pos (degree a + (m - 1))

theorem hardyMonomialNorm_ne_zero (a : HardyIndex m) : hardyMonomialNorm a ≠ 0 :=
  (hardyMonomialNorm_pos a).ne'

@[simp] theorem hardyMonomialNorm_zero (m : ℕ) : hardyMonomialNorm (0 : HardyIndex m) = 1 := by
  have h : ((m - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m - 1)
  simp [hardyMonomialNorm, degree, h]

private theorem factorialProduct_raise (j : Fin m) (a : HardyIndex m) :
    (∏ i, (raise j a i).factorial) = (a j + 1) * ∏ i, (a i).factorial := by
  have hj : j ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ j
  have ht : (∏ i ∈ Finset.univ.erase j, (raise j a i).factorial) =
      ∏ i ∈ Finset.univ.erase j, (a i).factorial := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [raise_other j a (Finset.ne_of_mem_erase hi)]
  calc
    (∏ i, (raise j a i).factorial) =
        (raise j a j).factorial * ∏ i ∈ Finset.univ.erase j, (raise j a i).factorial :=
      (Finset.mul_prod_erase Finset.univ _ hj).symm
    _ = (a j + 1) * ((a j).factorial * ∏ i ∈ Finset.univ.erase j, (a i).factorial) := by
      rw [raise_same, Nat.factorial_succ, ht, mul_assoc]
    _ = _ := congrArg ((a j + 1) * ·)
      (Finset.mul_prod_erase Finset.univ (fun i => (a i).factorial) hj)

theorem hardyMonomialNorm_raise (j : Fin m) (a : HardyIndex m) :
    hardyMonomialNorm (raise j a) = shiftWeight j a * hardyMonomialNorm a := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hd : (degree (raise j a) + (m - 1)).factorial =
      (degree a + m) * (degree a + (m - 1)).factorial := by
    rw [degree_raise, show degree a + 1 + (m - 1) = degree a + (m - 1) + 1 by omega,
      Nat.factorial_succ, show degree a + (m - 1) + 1 = degree a + m by omega]
  simp only [hardyMonomialNorm, shiftWeight, factorialProduct_raise, hd, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  rw [← Real.sqrt_mul (x := ((a j : ℝ) + 1) / ((degree a : ℝ) + m)) (by positivity),
    div_mul_div_comm, mul_assoc]

end CriticalEmbedding.NewBatch04
