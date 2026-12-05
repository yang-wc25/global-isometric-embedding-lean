module

public import CriticalEmbedding.NewBatch04.CompactDiagonal
public import CriticalEmbedding.NewBatch04.HardyModel

/-! The compact reciprocal-degree multiplier on the normalized Hardy monomials. -/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

/-- The real scalar by which the factor common to all commutators acts in degree `|α|`. -/
def degreeWeight (α : HardyIndex m) : ℝ := 1 / ((degree α : ℝ) + m)

theorem degreeWeight_nonneg (α : HardyIndex m) : 0 ≤ degreeWeight α := by
  unfold degreeWeight
  positivity

theorem norm_degreeWeight (α : HardyIndex m) :
    ‖(degreeWeight α : ℂ)‖ = degreeWeight α := by
  simp [abs_of_nonneg (degreeWeight_nonneg α)]

theorem norm_degreeWeight_le_one (hm : 0 < m) (α : HardyIndex m) :
    ‖(degreeWeight α : ℂ)‖ ≤ 1 := by
  rw [norm_degreeWeight, degreeWeight, div_le_one (by positivity)]
  exact_mod_cast (show 1 ≤ degree α + m by omega)

/-- The reciprocal total-degree multiplier on the full coefficient space. -/
def degreeReciprocal (m : ℕ) (hm : 0 < m) : HardySpace m →L[ℂ] HardySpace m :=
  weightedDiagonal (fun α ↦ (degreeWeight α : ℂ)) 1 zero_le_one (norm_degreeWeight_le_one hm)

theorem degreeReciprocal_single (m : ℕ) (hm : 0 < m) (α : HardyIndex m) (z : ℂ) :
    degreeReciprocal m hm (lp.single 2 α z) = lp.single 2 α ((degreeWeight α : ℂ) * z) :=
  weightedDiagonal_single _ _ _ _ _ _

/-- An explicit finite-rank approximation, with truncation error at most `1 / (k+1+m)`. -/
theorem degreeReciprocal_tail_norm_le (m : ℕ) (hm : 0 < m) (k : ℕ) :
    ‖degreeReciprocal m hm - finiteDiagonal (fun α : HardyIndex m ↦ (degreeWeight α : ℂ))
      (finite_degree_le k).toFinset‖ ≤ 1 / ((k : ℝ) + 1 + m) := by
  apply diagonal_tail_norm_le _ _ _ _ (by positivity)
  intro α hα
  have hdeg : k < degree α := by
    simpa using hα
  rw [norm_degreeWeight, degreeWeight]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right hdeg m

/-- The reciprocal degree factor on the actual multivariable Hardy coefficient space is compact. -/
theorem isCompactOperator_degreeReciprocal (m : ℕ) (hm : 0 < m) :
    IsCompactOperator (degreeReciprocal m hm) := by
  apply isCompactOperator_diagonal
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨(finite_degree_le k).toFinset, ?_⟩
  intro α hα
  have hdeg : k < degree α := by simpa using hα
  rw [norm_degreeWeight, degreeWeight]
  apply le_trans _ hk.le
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (show k + 1 ≤ degree α + m by omega)

end CriticalEmbedding.NewBatch04
