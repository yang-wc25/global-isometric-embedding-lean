module

import CriticalEmbedding.CompactParametrix.FiniteLocalLemmaExp
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CriticalEmbedding.CompactParametrix

open MeasureTheory ProbabilityTheory

example {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Finset ι) (A : ι → Set Ω) (Γ : ι → Finset ι) (D : ℕ) (p : ℝ)
    (hA : ∀ i ∈ S, MeasurableSet (A i))
    (hdeg : ∀ i ∈ S, (Γ i).card ≤ D)
    (hsmall : ∀ i ∈ S, μ.real (A i) ≤ p)
    (hp : Real.exp 1 * p * ((D : ℝ) + 1) < 1)
    (hjoint : ∀ i ∈ S, ∀ T : Finset ι, T ⊆ S → i ∉ T →
      Disjoint (T : Set ι) (Γ i : Set ι) →
      μ.real (A i ∩ (⋂ j ∈ T, (A j)ᶜ)) =
        μ.real (A i) * μ.real (⋂ j ∈ T, (A j)ᶜ)) :
    ∃ ω, ∀ i ∈ S, ω ∉ A i := by
  have h := finite_local_lemma_avoidance_of_exp_mul_lt_one μ S A Γ D p hA hdeg hsmall hp hjoint
  obtain ⟨ω, hω⟩ := nonempty_of_measureReal_ne_zero ((Real.exp_pos _).trans_le h).ne'
  exact ⟨ω, Set.mem_iInter₂.mp hω⟩

example {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ι → Set Ω) : 1 ≤ μ.real Set.univ := by
  have h := finite_local_lemma_avoidance_of_exp_mul_lt_one μ (∅ : Finset ι) A (fun _ => ∅)
    0 (-1) (by simp) (by simp) (by simp)
    (by norm_num; linarith [Real.exp_pos 1]) (by simp)
  convert h using 1 <;> simp

private noncomputable abbrev eightLaw : Measure (Fin 8) := uniformOn Set.univ

private theorem singleton_mass : eightLaw.real ({0} : Set (Fin 8)) = 1 / 8 := by
  rw [measureReal_def, eightLaw, uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div]
  norm_num

-- With two labels, a set of nonneighbors excluding the label itself has to be empty.
private theorem no_other_label :
    ∀ (i : Bool) (T : Finset Bool), i ∉ T → Disjoint T {(!i)} → T = ∅ := by
  decide

example : Real.exp (-1) ≤ eightLaw.real (⋂ i ∈ (Finset.univ : Finset Bool),
      ({0} : Set (Fin 8))ᶜ) ∧
    eightLaw.real (⋂ i ∈ (Finset.univ : Finset Bool), ({0} : Set (Fin 8))ᶜ) = 7 / 8 := by
  have hnorm := Real.norm_exp_sub_one_sub_id_le (x := 1) (by norm_num)
  have hupper : |Real.exp 1 - 1 - 1| ≤ 1 := by
    simpa only [Real.norm_eq_abs, abs_one, one_pow] using hnorm
  have h := finite_local_lemma_avoidance_of_exp_mul_lt_one eightLaw Finset.univ
    (fun _ : Bool => ({0} : Set (Fin 8))) (fun i => {(!i)}) 1 (1 / 8)
    (fun _ _ => measurableSet_singleton _) (by simp) (fun _ _ => singleton_mass.le)
    (by norm_num; linarith [(abs_le.mp hupper).2])
    (by
      intro i _ T _ hi hd
      have hd' : Disjoint T {(!i)} :=
        Finset.disjoint_left.mpr (fun _ ha hb => Set.disjoint_left.mp hd ha hb)
      obtain rfl := no_other_label i T hi hd'
      simp)
  constructor
  · calc
      Real.exp (-1) = Real.exp (-(Finset.univ : Finset Bool).card / ((1 : ℝ) + 1)) := by
        norm_num
      _ ≤ _ := by simpa only [Nat.cast_one] using h
  · have hs : (⋂ i ∈ (Finset.univ : Finset Bool), ({0} : Set (Fin 8))ᶜ) = ({0} : Set (Fin 8))ᶜ := by
      ext z
      constructor
      · intro hz
        exact Set.mem_iInter₂.mp hz false (Finset.mem_univ _)
      · intro hz
        exact Set.mem_iInter₂.mpr (fun _ _ => hz)
    rw [hs, probReal_compl_eq_one_sub (measurableSet_singleton _), singleton_mass]
    norm_num

#check @finite_local_lemma_avoidance_of_exp_mul_lt_one
#print axioms finite_local_lemma_avoidance_of_exp_mul_lt_one

end CriticalEmbedding.CompactParametrix
