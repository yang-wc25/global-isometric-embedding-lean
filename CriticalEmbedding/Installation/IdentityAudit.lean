import CriticalEmbedding.Installation.Candidates

/-! Exact divided error identity for a finite history of actual Gram samples.
This algebraic lemma is the coefficientwise telescope in TeX 2291–2295.
It includes the retained height and nonzero slope denominators. -/

namespace CriticalEmbedding.Installation.IdentityAudit

open Candidates Lean.Grind

variable {R : Type u} [Field R]

private theorem addDebit (initial : R) (stages : List (StageSample R)) :
    stages.foldl (fun acc stage => acc + stage.debit) initial =
      initial + totalDebit stages := by
  induction stages generalizing initial with
  | nil =>
    simp only [totalDebit, List.foldl_nil, Semiring.add_zero]
  | cons stage rest ih =>
    change rest.foldl _ (initial + stage.debit) =
      initial + rest.foldl _ (0 + stage.debit)
    rw [ih (initial + stage.debit), ih (0 + stage.debit)]
    grind

private theorem totalDebit_cons (stage : StageSample R) (rest : List (StageSample R)) :
    totalDebit (stage :: rest) = stage.debit + totalDebit rest := by
  change rest.foldl _ (0 + stage.debit) = _
  rw [addDebit, AddCommMonoid.zero_add]

private theorem reweight (slope terminal amount : R) (hs : slope ≠ 0) :
    (slope / terminal) ^ 2 * (amount / slope ^ 2) = amount / terminal ^ 2 := by
  simp only [Field.div_eq_mul_inv, Semiring.pow_two, Field.inv_mul]
  calc
    _ = (slope * slope⁻¹) * (slope * slope⁻¹) *
          (amount * (terminal⁻¹ * terminal⁻¹)) := by
            simp only [Semiring.mul_assoc, CommSemiring.mul_comm, CommSemiring.mul_left_comm]
    _ = _ := by rw [Field.mul_inv_cancel hs, Semiring.one_mul, Semiring.one_mul]

private theorem balance (target terminal initial : R) (stages : List (StageSample R))
    (hs : ∀ stage ∈ stages, stage.slope ≠ 0) :
    (target - finalGram initial stages) / terminal ^ 2 =
      (target - initial - totalDebit stages) / terminal ^ 2 -
        chargedErrors terminal initial stages := by
  induction stages generalizing initial with
  | nil =>
    simp only [totalDebit, finalGram, chargedErrors, List.foldl_nil]
    grind
  | cons stage rest ih =>
    have hhead := hs stage (List.mem_cons_self ..)
    have htail := ih stage.gramAfter (fun s h => hs s (List.mem_cons_of_mem _ h))
    change (target - finalGram stage.gramAfter rest) / terminal ^ 2 = _
    rw [htail, totalDebit_cons]
    simp only [chargedErrors, stageError]
    rw [reweight _ _ _ hhead]
    simp only [Field.div_eq_mul_inv]
    grind

/-- Each old Gram discrepancy is charged at its own scale before division by
the terminal square. The horizontal target debit accounts for the height of
the original orthogonal-sum placement. -/
theorem terminalIdentity (target horizontalGram heightGram terminalSlope : R)
    (stages : List (StageSample R)) :
    terminalIdentityAt target horizontalGram heightGram terminalSlope stages := by
  intro _ hs
  have h := balance target terminalSlope (horizontalGram + heightGram) stages hs
  have hbase : target - (horizontalGram + heightGram) = target - heightGram - horizontalGram := by
    grind
  rw [hbase] at h
  exact h

end CriticalEmbedding.Installation.IdentityAudit

#print axioms CriticalEmbedding.Installation.IdentityAudit.terminalIdentity
