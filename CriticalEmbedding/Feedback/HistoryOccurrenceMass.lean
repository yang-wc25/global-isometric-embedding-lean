import CriticalEmbedding.Feedback.HistoryMixedCoefficients

/-! # Prices of the actual signed occurrences before the common draw

A repeated letter may cancel some or all of its occurrences.  The
estimate applies to every test in the incidence family, independently
of the support and of which signed word will be requested later. -/

noncomputable section
open Set Function
open scoped BigOperators Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
variable {Key : Type*} [DecidableEq Key]

theorem history_occurrence_mass (s : Fin 4 → Fin 3) (letter : Fin 4 → Key) :
    let m : Key →₀ ℤ := ∑ i : Fin 4, Finsupp.single (letter i) (((s i).val:ℤ)-1)
    (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4 := by
  intro m
  let part := fun i : Fin 4 => Finsupp.single (letter i) (((s i).val:ℤ)-1)
  have expand (a : Key) : (m a:ℝ) = ∑ i, (part i a:ℝ) := by
    simp only [m,part,Finsupp.finsetSum_apply,Int.cast_sum]
  have price (i : Fin 4) : (∑ a ∈ m.support, |(part i a:ℝ)|) ≤ 1 := by
    have off (a : Key) (ne : a ≠ letter i) : |(part i a:ℝ)| = 0 := by
      simp [part,Finsupp.single_apply,Ne.symm ne]
    by_cases active : letter i ∈ m.support
    · rw [Finset.sum_eq_single_of_mem (letter i) active (fun a _ ne => off a ne)]
      have bound : |((((s i).val:ℤ)-1):ℝ)| ≤ 1 := by
        generalize s i = t
        fin_cases t <;> norm_num
      simpa only [part,Finsupp.single_eq_same] using bound
    · have none (a : Key) (ha : a ∈ m.support) : a ≠ letter i := by
        rintro rfl
        exact active ha
      rw [Finset.sum_eq_zero (fun a ha => off a (none a ha))]
      exact zero_le_one
  calc
    _ ≤ ∑ a ∈ m.support, ∑ i, |(part i a:ℝ)| := by
      apply Finset.sum_le_sum
      intro a _
      rw [expand]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ a ∈ m.support, |(part i a:ℝ)| := Finset.sum_comm
    _ ≤ ∑ _i : Fin 4, (1:ℝ) := Finset.sum_le_sum (fun i _ => price i)
    _ = 4 := by norm_num

#print axioms history_occurrence_mass

theorem history_occurrence_pair (zone : Key → Finset Key)
    (s : Fin 4 → Fin 3) (letter : Fin 4 → Key)
    (visible : ∀ i j, letter j ∈ zone (letter i)) :
    let m : Key →₀ ℤ := ∑ i : Fin 4, Finsupp.single (letter i) (((s i).val:ℤ)-1)
    2 ≤ m.support.card →
    (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4 ∧
    ∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b ∧
      ∀ x ∈ m.support, x ∈ zone a ∧ x ∈ zone b := by
  intro m multiple
  obtain ⟨a,ha,b,hb,different⟩ := Finset.one_lt_card.mp multiple
  have leaf (x) (hx : x ∈ m.support) : ∃ i, letter i = x := by
    by_contra! absent
    apply Finsupp.mem_support_iff.mp hx
    simp [m,Finsupp.finsetSum_apply,Finsupp.single_apply,absent]
  refine ⟨history_occurrence_mass s letter,a,ha,b,hb,different,?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := leaf a ha
  obtain ⟨j,rfl⟩ := leaf b hb
  obtain ⟨k,rfl⟩ := leaf x hx
  exact ⟨visible i k,visible j k⟩

#print axioms history_occurrence_pair

end CriticalEmbedding.Feedback.PhysicalBand
