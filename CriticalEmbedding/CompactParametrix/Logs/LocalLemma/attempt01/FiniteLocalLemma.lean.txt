module

public import Mathlib.MeasureTheory.Measure.Real

/-! A finite local lemma for measurable events with joint independence from nonneighbors. -/

public section

open MeasureTheory

namespace CriticalEmbedding.CompactParametrix

/-- Multiply one insertion estimate for each element of a finite increment. -/
private theorem iterate_insert_bound {ι : Type*} [DecidableEq ι]
    (q : Finset ι → ℝ) (a : ℝ) (ha : 0 ≤ a) (R N : Finset ι)
    (step : ∀ U ⊆ N, ∀ j ∈ N, j ∉ U →
      a * q (R ∪ U) ≤ q (insert j (R ∪ U))) :
    a ^ N.card * q R ≤ q (R ∪ N) := by
  refine Finset.induction_on' N (motive := fun U => a ^ U.card * q R ≤ q (R ∪ U)) ?_ ?_
  · simp
  · intro j U hjN hUN hjU ih
    rw [Finset.card_insert_of_notMem hjU, Finset.union_insert]
    calc
      a ^ (U.card + 1) * q R = a * (a ^ U.card * q R) := by rw [pow_succ]; ring
      _ ≤ a * q (R ∪ U) := mul_le_mul_of_nonneg_left ih ha
      _ ≤ q (insert j (R ∪ U)) := step U hUN j hjN hjU

/-- The finite symmetric local lemma, with the avoidance mass taken in the original law. -/
theorem finite_local_lemma_avoidance
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Finset ι) (A : ι → Set Ω) (Γ : ι → Finset ι) (D : ℕ) (x : ℝ)
    (hx : 0 ≤ x) (hx1 : x < 1)
    (hA : ∀ i ∈ S, MeasurableSet (A i))
    (hdeg : ∀ i ∈ S, (Γ i).card ≤ D)
    (hsmall : ∀ i ∈ S, μ.real (A i) ≤ x * (1 - x) ^ D)
    (hjoint : ∀ i ∈ S, ∀ T : Finset ι, T ⊆ S → i ∉ T →
      Disjoint (T : Set ι) (Γ i : Set ι) →
      μ.real (A i ∩ (⋂ j ∈ T, (A j)ᶜ)) =
        μ.real (A i) * μ.real (⋂ j ∈ T, (A j)ᶜ)) :
    (1 - x) ^ S.card ≤ μ.real (⋂ j ∈ S, (A j)ᶜ) := by
  classical
  let H (T : Finset ι) : Set Ω := ⋂ j ∈ T, (A j)ᶜ
  let q (T : Finset ι) : ℝ := μ.real (H T)
  have ha : 0 ≤ 1 - x := (sub_pos.mpr hx1).le
  have ha1 : 1 - x ≤ 1 := sub_le_self _ hx
  have hsplit (T : Finset ι) (i : ι) (hi : i ∈ S) :
      μ.real (A i ∩ H T) + q (insert i T) = q T := by
    have hdiff : H (insert i T) = H T \ A i := by
      dsimp only [H]
      rw [Finset.set_biInter_insert, Set.sdiff_eq_compl_inter]
    change μ.real (A i ∩ H T) + μ.real (H (insert i T)) = μ.real (H T)
    rw [hdiff, Set.inter_comm (A i)]
    exact measureReal_inter_add_sdiff (hA i hi)
  have hinsert : ∀ T : Finset ι, T ⊆ S → ∀ i ∈ S, i ∉ T →
      (1 - x) * q T ≤ q (insert i T) := by
    intro T
    refine Finset.strongInductionOn T ?_
    intro T ih hTS i hiS hiT
    let R := T \ Γ i
    let N := T ∩ Γ i
    have hRT : R ⊆ T := Finset.sdiff_subset
    have hNT : N ⊆ T := Finset.inter_subset_left
    have hRN : R ∪ N = T := Finset.sdiff_union_inter T (Γ i)
    have hcost : (1 - x) ^ N.card * q R ≤ q T := by
      rw [← hRN]
      apply iterate_insert_bound q (1 - x) ha R N
      intro U hUN j hjN hjU
      have hjT : j ∈ T := hNT hjN
      have hjΓ : j ∈ Γ i := (Finset.mem_inter.mp hjN).2
      have hjRU : j ∉ R ∪ U := by
        intro hj
        rcases Finset.mem_union.mp hj with hjR | hjU'
        · exact (Finset.mem_sdiff.mp hjR).2 hjΓ
        · exact hjU hjU'
      have hRUT : R ∪ U ⊆ T := Finset.union_subset hRT (fun _ hk => hNT (hUN hk))
      have hproper : R ∪ U ⊂ T :=
        (Finset.ssubset_iff_of_subset hRUT).2 ⟨j, hjT, hjRU⟩
      exact ih (R ∪ U) hproper (fun _ hk => hTS (hRUT hk)) j (hTS hjT) hjRU
    have hdisj : Disjoint (R : Set ι) (Γ i : Set ι) := by
      apply Set.disjoint_left.mpr
      intro j hj
      exact (Finset.mem_sdiff.mp hj).2
    have hHR : H T ⊆ H R :=
      Set.biInter_subset_biInter_left (show (R : Set ι) ⊆ (T : Set ι) from hRT)
    have hbD : N.card ≤ D :=
      (Finset.card_le_card (show N ⊆ Γ i from Finset.inter_subset_right)).trans (hdeg i hiS)
    have hnonneg : 0 ≤ q R := measureReal_nonneg
    have hbad : μ.real (A i ∩ H T) ≤ x * q T := calc
      μ.real (A i ∩ H T) ≤ μ.real (A i ∩ H R) :=
        measureReal_mono (fun _ hz => ⟨hz.1, hHR hz.2⟩)
      _ = μ.real (A i) * q R :=
        hjoint i hiS R (fun _ hk => hTS (hRT hk)) (fun hk => hiT (hRT hk)) hdisj
      _ ≤ (x * (1 - x) ^ D) * q R := mul_le_mul_of_nonneg_right (hsmall i hiS) hnonneg
      _ ≤ (x * (1 - x) ^ N.card) * q R :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha ha1 hbD) hx) hnonneg
      _ = x * ((1 - x) ^ N.card * q R) := mul_assoc _ _ _
      _ ≤ x * q T := mul_le_mul_of_nonneg_left hcost hx
    linarith only [hsplit T i hiS, hbad]
  have hwhole := iterate_insert_bound q (1 - x) ha ∅ S (by
    intro U hUS j hjS hjU
    simpa only [Finset.empty_union] using hinsert U hUS j hjS hjU)
  simpa [q, H] using hwhole

end CriticalEmbedding.CompactParametrix
