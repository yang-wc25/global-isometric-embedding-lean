import CriticalEmbedding.Feedback.PhysicalBandAtoms

/-! Recover one complete angular moment from the corresponding terms
of the installed weight. Each field has already been multiplied by
both square roots. The omitted addresses have exactly zero mass. -/

noncomputable section
open Function
open scoped Classical BigOperators
namespace CriticalEmbedding.Endpoint.PhysicalSampleRoom

variable {U L : Type*} [Fintype U] {N : ℕ}
  (ix : U ↪ L) (block : Fin N → L) (gain : ℝ) (mass : Fin N → ℝ)

/-- Read one room, sheet and site in the actual order of the installed columns. -/
def chargedProjection (f : Fin N → ℝ) : ℝ :=
  ∑ p, ∑ b, if ix p = block b then (Real.sqrt gain * Real.sqrt (mass b))^2 • f b else 0

theorem projected_column_sum (ng : 0 ≤ gain) (nm : ∀ b, 0 ≤ mass b)
    (occurs : ∀ b, 0 < mass b ↔ ∃! p, ix p = block b) (f : Fin N → ℝ) :
    chargedProjection ix block gain mass f = gain * ∑ b, mass b • f b := by
  unfold chargedProjection
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b _
  by_cases active : 0 < mass b
  · obtain ⟨p,hp,unique⟩ := (occurs b).mp active
    rw [Finset.sum_eq_single p]
    · rw [if_pos hp,mul_pow,Real.sq_sqrt ng,Real.sq_sqrt (nm b)]
      simp only [smul_eq_mul,mul_assoc]
    · intro i _ h
      exact if_neg (fun e => h (unique i e))
    · exact fun h => False.elim (h (Finset.mem_univ _))
  · have vanish := (nm b).antisymm (le_of_not_gt active)
    simp only [← vanish,Real.sqrt_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_smul,
      ite_self,Finset.sum_const_zero]

theorem projected_column_weight (ng : 0 ≤ gain) (nm : ∀ b, 0 ≤ mass b)
    (occurs : ∀ b, 0 < mass b ↔ ∃! p, ix p = block b)
    {volume cut lower factor sheet : ℝ} (nv : 0 ≤ volume) (ns : 0 ≤ sheet)
    (gate : lower ≤ cut) (reserve : volume * cut / 2 ≤ factor)
    (total : (∑ b, mass b) = factor * sheet) :
    let weight := chargedProjection ix block gain mass (fun _ => 1)
    weight = gain * (factor * sheet) ∧ gain * ((volume * lower / 2) * sheet) ≤ weight := by
  intro weight
  have formula : weight = gain * (factor * sheet) := by
    dsimp only [weight]
    rw [projected_column_sum ix block gain mass ng nm occurs]
    simpa only [smul_eq_mul,mul_one] using congrArg (gain * ·) total
  refine ⟨formula,?_⟩
  rw [formula]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left gate nv)
      (by norm_num : (0:ℝ) ≤ 2)).trans reserve) ns) ng

#print axioms chargedProjection
#print axioms projected_column_sum
#print axioms projected_column_weight

end CriticalEmbedding.Endpoint.PhysicalSampleRoom
