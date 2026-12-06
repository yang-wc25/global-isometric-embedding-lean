module

public import CriticalEmbedding.CompactParametrix.FiniteLocalLemmaExp
public import Mathlib.Probability.Independence.Basic

/-! The finite local lemma for events depending on independent coordinate σ-algebras. -/

public section

open MeasureTheory

namespace CriticalEmbedding.CompactParametrix

/-- Counts of coordinates per event and events per coordinate give a lower bound for the
probability of avoiding all the events in the same law. -/
theorem finite_local_lemma_avoidance_of_coordinate_incidence
    {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : κ → MeasurableSpace Ω) (hm : ∀ a, m a ≤ mΩ)
    (hind : ProbabilityTheory.iIndep m μ)
    (S : Finset ι) (A : ι → Set Ω) (L : ι → Finset κ) (H : κ → Finset ι)
    (k c : ℕ) (p : ℝ)
    (hA : ∀ i ∈ S, MeasurableSet[⨆ a ∈ (L i : Set κ), m a] (A i))
    (hL : ∀ i ∈ S, (L i).card ≤ k)
    (hH : ∀ i ∈ S, ∀ a ∈ L i, i ∈ H a ∧ (H a).card ≤ c + 1)
    (hsmall : ∀ i ∈ S, μ.real (A i) ≤ p)
    (hp : Real.exp 1 * p * (((k * c : ℕ) : ℝ) + 1) < 1) :
    Real.exp (-(S.card : ℝ) / (((k * c : ℕ) : ℝ) + 1)) ≤
      μ.real (⋂ i ∈ S, (A i)ᶜ) := by
  classical
  let Γ (i : ι) := (L i).biUnion fun a => (H a).erase i
  let block (J : Finset κ) : MeasurableSpace Ω := ⨆ a ∈ (J : Set κ), m a
  have hambient (J : Finset κ) : block J ≤ mΩ :=
    iSup₂_le fun a _ => hm a
  have hmono {J K : Finset κ} (hJK : J ⊆ K) : block J ≤ block K :=
    iSup₂_le fun a ha => le_iSup₂_of_le a (hJK ha) le_rfl
  refine finite_local_lemma_avoidance_of_exp_mul_lt_one μ S A Γ (k * c) p
    (fun i hi => hambient (L i) (A i) (hA i hi)) ?_ hsmall hp ?_
  · intro i hi
    calc
      (Γ i).card ≤ (L i).card * c := by
        apply Finset.card_biUnion_le_card_mul
        intro a ha
        obtain ⟨hiH, hcount⟩ := hH i hi a ha
        rw [Finset.card_erase_of_mem hiH]
        omega
      _ ≤ k * c := Nat.mul_le_mul_right c (hL i hi)
  · intro i hi T hTS hiT hTΓ
    let U := T.biUnion L
    have hdisjoint : Disjoint (L i : Set κ) (U : Set κ) := by
      apply Set.disjoint_left.mpr
      intro a hai hau
      obtain ⟨j, hjT, haj⟩ := Finset.mem_biUnion.mp (show a ∈ T.biUnion L from hau)
      have hji : j ≠ i := fun heq => hiT (heq ▸ hjT)
      have hjΓ : j ∈ Γ i := Finset.mem_biUnion.mpr
        ⟨a, hai, Finset.mem_erase.mpr ⟨hji, (hH j (hTS hjT) a haj).1⟩⟩
      exact Set.disjoint_left.mp hTΓ hjT hjΓ
    have havoid : MeasurableSet[block U] (⋂ j ∈ T, (A j)ᶜ) := by
      apply Finset.measurableSet_biInter
      intro j hjT
      have hsub : L j ⊆ U := by
        intro a ha
        exact Finset.mem_biUnion.mpr ⟨j, hjT, ha⟩
      exact (hmono hsub (A j) (hA j (hTS hjT))).compl
    have hblocks := ProbabilityTheory.indep_iSup_of_disjoint hm hind hdisjoint
    have hmass := (hblocks.indepSet_of_measurableSet (hA i hi) havoid).measure_inter_eq_mul
    simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal hmass

end CriticalEmbedding.CompactParametrix
